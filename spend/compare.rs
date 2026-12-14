//! Deterministic, synthetic single-key Elements script-path spends.
use std::io::Write;
use std::process::{Command, Stdio};

use simplicity::bit_machine::ExecutionError;
use simplicity::elements::confidential::{Asset, Value};
use simplicity::elements::encode::serialize;
use simplicity::elements::secp256k1_zkp::{Keypair, Message, Secp256k1};
use simplicity::elements::taproot::{ControlBlock, TaprootBuilder};
use simplicity::elements::{
    AssetId, BlockHash, LockTime, OutPoint, Script, Sequence, Transaction, TxIn, TxOut, Txid,
    Witness,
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

fn main() {
    let secp = Secp256k1::new();
    // Public test scalars only. The internal key also serves as a wrong signer.
    let key = Keypair::from_seckey_slice(&secp, &[1; 32]).unwrap();
    let internal = Keypair::from_seckey_slice(&secp, &[2; 32]).unwrap();
    let pk = key.x_only_public_key().0;
    let policy = Policy::Key(pk).commit();
    let script = Script::from(policy.cmr().to_byte_array().to_vec());
    let tree = TaprootBuilder::new()
        .add_leaf_with_ver(0, script.clone(), leaf_version())
        .unwrap()
        .finalize(&secp, internal.x_only_public_key().0)
        .unwrap();
    let control = tree
        .control_block(&(script.clone(), leaf_version()))
        .unwrap();
    assert!(control.verify_taproot_commitment(&secp, &tree.output_key(), &script));

    // Nonuniform bytes make accidental hash reversals visible.
    let bytes = |start: u8| std::array::from_fn(|i| start + i as u8);
    let asset = AssetId::from_byte_array(bytes(0x20));
    let spent = TxOut {
        asset: Asset::Explicit(asset),
        value: Value::Explicit(100_000),
        script_pubkey: Script::new_v1_p2tr_tweaked(tree.output_key()),
        ..Default::default()
    };
    let build = |fee, annex: &[u8], sig: [u8; 64], annex_arg| {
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
            policy.to_vec_without_witness(),
            script.as_bytes().to_vec(),
            control.serialize(),
        ]);
        if !annex.is_empty() {
            stack.push(annex);
        }
        let cmr = Cmr::from_byte_array(stack[2].try_into().unwrap());
        let cb = ControlBlock::from_slice(&stack[3]).unwrap();
        input.witness.script_witness = stack;
        let payment = TxOut {
            value: Value::Explicit(100_000 - fee),
            script_pubkey: Script::new_v1_p2tr(&secp, pk, None),
            ..spent.clone()
        };
        let tx = Transaction {
            version: 2,
            lock_time: LockTime::from_consensus(100),
            input: vec![input],
            output: vec![payment, TxOut::new_fee(fee, asset)],
        };
        ElementsEnv::new(
            tx,
            vec![spent.clone().into()],
            0,
            cmr,
            cb,
            annex_arg,
            BlockHash::from_byte_array(bytes(0x60)),
        )
    };
    let env = |fee, annex: &[u8], sig| build(fee, annex, sig, None);
    let hash = |fee, annex: &[u8]| digest(&env(fee, annex, [0; 64]));
    let sign = |h: Hash, k| {
        secp.sign_schnorr_no_aux_rand(&Message::from_digest(h.to_byte_array()), k)
            .serialize()
    };

    let base = hash(500, &[]);
    let valid = sign(base, &key);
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
        check(name, env(fee, &[], sig), &spent, expected, None);
    }

    // The constructor argument alone is observable through annex(), but the
    // pinned Rust adapter takes the signing payload from the witness stack.
    let arg = vec![0x50, 0x11, 0x22];
    let arg_only = build(500, &[], valid, Some(arg.clone()));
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
                &spent,
                matched,
                Some((full, marked)),
            );
        }
    }
}
