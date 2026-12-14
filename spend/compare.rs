//! Deterministic, synthetic single-key Elements script-path spends.
use std::io::Write;
use std::process::{Command, Stdio};

use simplicity::bit_machine::ExecutionError;
use simplicity::elements::confidential::{Asset, AssetBlindingFactor, Value, ValueBlindingFactor};
use simplicity::elements::encode::serialize;
use simplicity::elements::secp256k1_zkp::{Keypair, Message, Secp256k1, XOnlyPublicKey};
use simplicity::elements::taproot::{ControlBlock, TaprootBuilder};
use simplicity::elements::{
    AssetBlindingNonce, AssetEntropy, AssetId, BlockHash, LockTime, OutPoint, Script, Sequence,
    Transaction, TxIn, TxOut, Txid, Witness,
};
use simplicity::hashes::sha256::Hash;
use simplicity::jet::Elements;
use simplicity::jet::elements::ElementsEnv;
use simplicity::{BitIter, Cmr, Policy, RedeemNode, SpendError, leaf_version};

type Env = ElementsEnv<Transaction>;

fn digest(env: &Env) -> Hash {
    env.c_tx_env().try_sighash_all().unwrap()
}

fn reference(env: &Env, spent: &TxOut, node: &RedeemNode) -> String {
    let mut child = Command::new(std::env::args_os().nth(1).expect("path to c-signed"))
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    let mut input = child.stdin.take().unwrap();
    input
        .write_all(&env.genesis_hash().to_byte_array())
        .unwrap();
    input.write_all(&env.tx().txid().to_byte_array()).unwrap();
    input.write_all(node.amr().as_ref()).unwrap();
    input.write_all(&serialize(spent)).unwrap();
    input.write_all(&serialize(env.tx())).unwrap();
    drop(input);
    let output = child.wait_with_output().unwrap();
    assert!(output.status.success(), "C spend failed: {}", output.status);
    String::from_utf8(output.stdout).unwrap()
}

fn check(name: &str, env: Env, spent: &TxOut, expected: &str, marked: Option<(Hash, &str)>) {
    let stack = &env.tx().input[0].witness.script_witness;
    let node =
        RedeemNode::decode::<_, _, Elements>(BitIter::from(&stack[1]), BitIter::from(&stack[0]))
            .unwrap();
    let result = match env.verify_spend(&node, 0, 50 + stack.size() as u64) {
        Ok(()) => "ok",
        Err(SpendError::Execution(ExecutionError::JetFailed(_))) => "jet",
        other => panic!("{name}: unexpected Rust spend {other:?}"),
    };
    let row = |hash, status| match status {
        "ok" => format!("{hash} ok {}\n", node.ihr()),
        "jet" => format!("{hash} jet\n"),
        _ => unreachable!(),
    };
    let hash = digest(&env);
    let mut want = row(hash, result);
    if let Some((other_hash, other_result)) = marked {
        assert_ne!(hash, other_hash);
        want += &row(other_hash, other_result);
    }
    let actual = reference(&env, spent, &node);
    assert_eq!(actual, want, "{name}: C vs Rust and marker control");
    assert_eq!(result, expected, "{name}: unexpected joint result");
    println!("{name} C=Rust={result} sighash={hash}");
    if let Some((h, status)) = marked {
        println!("  including 0x50 in raw C annex: C={status} Rust={result} C-sighash={h}");
    }
}

#[derive(Clone, Copy)]
enum Change {
    None,
    Confidential,
    Issue,
    Reissue,
    Lock(u32),
    Final,
}

impl Change {
    fn apply(self, tx: &mut Transaction) {
        let input = &mut tx.input[0];
        match self {
            Self::None => {}
            Self::Lock(n) => tx.lock_time = LockTime::from_consensus(n),
            Self::Final => input.sequence = Sequence::MAX,
            Self::Issue | Self::Reissue => {
                let issuance = &mut input.asset_issuance;
                issuance.asset_entropy = AssetEntropy::from_byte_array([0x55; 32]);
                issuance.amount = Value::Explicit(47);
                if matches!(self, Self::Issue) {
                    issuance.inflation_keys = Value::Explicit(1);
                } else {
                    issuance.asset_blinding_nonce = AssetBlindingNonce::from_byte_array([3; 32]);
                }
            }
            Self::Confidential => {
                let secp = Secp256k1::new();
                let payment = &mut tx.output[0];
                let asset = payment.asset.explicit().unwrap();
                let value = payment.value.explicit().unwrap();
                let abf = AssetBlindingFactor::from_slice(&[4; 32]).unwrap();
                let vbf = ValueBlindingFactor::from_slice(&[5; 32]).unwrap();
                payment.asset = Asset::new_confidential(&secp, asset, abf);
                payment.value = Value::new_confidential_from_assetid(&secp, value, asset, vbf, abf);
            }
        }
    }
}

// Nonuniform bytes make accidental hash reversals visible.
fn bytes(start: u8) -> [u8; 32] {
    std::array::from_fn(|i| start + i as u8)
}

fn sign(hash: Hash, key: &Keypair) -> [u8; 64] {
    Secp256k1::signing_only()
        .sign_schnorr_no_aux_rand(&Message::from_digest(hash.to_byte_array()), key)
        .serialize()
}

struct Fixture {
    program: Vec<u8>,
    script: Script,
    control: ControlBlock,
    spent: TxOut,
    recipient: Script,
}

impl Fixture {
    fn new(policy: Policy<XOnlyPublicKey>, internal: XOnlyPublicKey, pk: XOnlyPublicKey) -> Self {
        let secp = Secp256k1::new();
        let policy = policy.commit();
        let script = Script::from(policy.cmr().to_byte_array().to_vec());
        let tree = TaprootBuilder::new()
            .add_leaf_with_ver(0, script.clone(), leaf_version())
            .unwrap()
            .finalize(&secp, internal)
            .unwrap();
        let control = tree
            .control_block(&(script.clone(), leaf_version()))
            .unwrap();
        assert!(control.verify_taproot_commitment(&secp, &tree.output_key(), &script));

        let asset = AssetId::from_byte_array(bytes(0x20));
        let spent = TxOut {
            asset: Asset::Explicit(asset),
            value: Value::Explicit(100_000),
            script_pubkey: Script::new_v1_p2tr_tweaked(tree.output_key()),
            ..Default::default()
        };

        Self {
            program: policy.to_vec_without_witness(),
            script,
            control,
            spent,
            recipient: Script::new_v1_p2tr(&secp, pk, None),
        }
    }

    fn build(
        &self,
        fee: u64,
        annex: &[u8],
        sig: [u8; 64],
        annex_arg: Option<Vec<u8>>,
        change: Change,
    ) -> Env {
        let mut input = TxIn {
            previous_output: OutPoint {
                txid: Txid::from_byte_array(bytes(0x40)),
                vout: 1,
            },
            sequence: Sequence::ENABLE_LOCKTIME_NO_RBF,
            ..Default::default()
        };
        let mut stack = Witness::from(vec![
            sig.to_vec(),
            self.program.clone(),
            self.script.as_bytes().to_vec(),
            self.control.serialize(),
        ]);
        if !annex.is_empty() {
            stack.push(annex);
        }
        let cmr = Cmr::from_byte_array(stack[2].try_into().unwrap());
        let cb = ControlBlock::from_slice(&stack[3]).unwrap();
        input.witness.script_witness = stack;
        let payment = TxOut {
            value: Value::Explicit(100_000 - fee),
            script_pubkey: self.recipient.clone(),
            ..self.spent.clone()
        };
        let mut tx = Transaction {
            version: 2,
            lock_time: LockTime::from_consensus(100),
            input: vec![input],
            output: vec![
                payment,
                TxOut::new_fee(fee, self.spent.asset.explicit().unwrap()),
            ],
        };
        change.apply(&mut tx);
        ElementsEnv::new(
            tx,
            vec![self.spent.clone().into()],
            0,
            cmr,
            cb,
            annex_arg,
            BlockHash::from_byte_array(bytes(0x60)),
        )
    }

    fn variant(&self, change: Change, sig: [u8; 64]) -> Env {
        self.build(500, &[], sig, None, change)
    }

    fn signed(&self, change: Change, key: &Keypair) -> Env {
        let hash = digest(&self.variant(change, [0; 64]));
        self.variant(change, sign(hash, key))
    }
}

fn main() {
    let secp = Secp256k1::new();
    // Public test scalars only. The internal key also serves as a wrong signer.
    let key = Keypair::from_seckey_slice(&secp, &[1; 32]).unwrap();
    let internal = Keypair::from_seckey_slice(&secp, &[2; 32]).unwrap();
    let pk = key.x_only_public_key().0;
    let tap_key = internal.x_only_public_key().0;
    let payment = Fixture::new(Policy::Key(pk), tap_key, pk);
    let env = |fee, annex: &[u8], sig| payment.build(fee, annex, sig, None, Change::None);
    let hash = |fee, annex: &[u8]| digest(&env(fee, annex, [0; 64]));
    let base = hash(500, &[]);
    let valid = sign(base, &key);

    for (name, change) in [
        ("confidential", Change::Confidential),
        ("issuance", Change::Issue),
        ("reissuance", Change::Reissue),
    ] {
        let stale = payment.variant(change, valid);
        assert_ne!(digest(&stale), base);
        check(&format!("{name}-stale"), stale, &payment.spent, "jet", None);
        check(
            name,
            payment.signed(change, &key),
            &payment.spent,
            "ok",
            None,
        );
    }

    let mut flipped = valid;
    flipped[63] ^= 1;
    let changed = hash(501, &[]);
    assert_ne!(base, changed);
    for (name, fee, sig, expected) in [
        ("signed", 500, valid, "ok"),
        ("bit-flip", 500, flipped, "jet"),
        ("wrong-key", 500, sign(base, &internal), "jet"),
        ("fee-changed", 501, valid, "jet"),
        ("fee-resigned", 501, sign(changed, &key), "ok"),
    ] {
        check(name, env(fee, &[], sig), &payment.spent, expected, None);
    }

    // The constructor argument alone is observable through annex(), but the
    // pinned Rust adapter takes the signing payload from the witness stack.
    let arg = vec![0x50, 0x11, 0x22];
    let arg_only = payment.build(500, &[], valid, Some(arg.clone()), Change::None);
    assert_eq!(arg_only.annex(), Some(&arg));
    assert_eq!(digest(&arg_only), base);

    // A doubled marker in the Rust stack yields the digest for C retaining one marker.
    for annex in [&[0x50][..], arg.as_slice()] {
        let payload = hash(500, annex);
        let full = hash(500, &[&[0x50], annex].concat());
        assert_ne!(base, payload);
        println!("annex={annex:02x?}");
        for (name, sig, matched, marked) in [
            ("annex-added", valid, "jet", "jet"),
            ("payload-signed", sign(payload, &key), "ok", "jet"),
            ("marker-signed", sign(full, &key), "jet", "ok"),
        ] {
            check(
                name,
                env(500, annex, sig),
                &payment.spent,
                matched,
                Some((full, marked)),
            );
        }
    }

    let policy = Policy::And {
        left: Policy::After(100).into(),
        right: Policy::Key(pk).into(),
    };
    let locked = Fixture::new(policy, tap_key, pk);
    // Sign each transaction independently, including the failing boundary cases.
    for (name, change, expected) in [
        ("before", Change::Lock(99), "jet"),
        ("at-height", Change::Lock(100), "ok"),
        ("after", Change::Lock(101), "ok"),
        ("time-lock", Change::Lock(500_000_000), "jet"),
        ("final-sequence", Change::Final, "jet"),
    ] {
        check(
            name,
            locked.signed(change, &key),
            &locked.spent,
            expected,
            None,
        );
    }
}
