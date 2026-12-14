//! Canonical Elements transaction environments and vectors for all 103 Elements jets.
use simplicity_core::jets::elements::*;
use simplicity_core::jets::tx::{
    BaseInputView, Hash, HeaderView, OptHash, TapView, parse_control_block,
};
use simplicity_core::sha256::{self, hash_bytes};

use crate::secp_cases::{FIELD_P, G2X, G3X, GX};
use crate::{BitBuf, Rng, push_ctx8, unhex, unhex32};

#[derive(Clone)]
pub struct IssuanceSpec {
    pub blinding_nonce: Hash,
    pub asset_entropy: Hash,
    pub amount: Amount,
    pub inflation_keys: Amount,
    pub amount_range_proof: Vec<u8>,
    pub inflation_keys_range_proof: Vec<u8>,
}

impl IssuanceSpec {
    fn none() -> Self {
        Self {
            blinding_nonce: [0; 32],
            asset_entropy: [0; 32],
            amount: Amount::None,
            inflation_keys: Amount::None,
            amount_range_proof: Vec::new(),
            inflation_keys_range_proof: Vec::new(),
        }
    }
}

#[derive(Clone)]
pub struct InputSpec {
    pub prev_txid: Hash,
    pub vout: u32,
    pub sequence: u32,
    pub pegin: Option<Hash>,
    pub annex: Option<Vec<u8>>,
    pub script_sig: Vec<u8>,
    pub txo_asset: Confidential,
    pub txo_amount: Amount,
    pub txo_script: Vec<u8>,
    pub issuance: IssuanceSpec,
}

impl InputSpec {
    fn plain(
        prev_txid: Hash,
        vout: u32,
        sequence: u32,
        asset: Confidential,
        amount: Amount,
    ) -> Self {
        Self {
            prev_txid,
            vout,
            sequence,
            pegin: None,
            annex: None,
            script_sig: Vec::new(),
            txo_asset: asset,
            txo_amount: amount,
            txo_script: Vec::new(),
            issuance: IssuanceSpec::none(),
        }
    }
}

#[derive(Clone)]
pub struct OutputSpec {
    pub asset: Confidential,
    pub amount: Amount,
    pub nonce: Confidential,
    pub script_pubkey: Vec<u8>,
    pub surjection_proof: Vec<u8>,
    pub range_proof: Vec<u8>,
}

impl OutputSpec {
    fn plain(asset: Confidential, amount: Amount, script_pubkey: Vec<u8>) -> Self {
        Self {
            asset,
            amount,
            nonce: Confidential::None,
            script_pubkey,
            surjection_proof: Vec::new(),
            range_proof: Vec::new(),
        }
    }

    fn fee(asset: Hash, amount: u64) -> Self {
        Self::plain(
            Confidential::Explicit(asset),
            Amount::Explicit(amount),
            Vec::new(),
        )
    }
}

#[derive(Clone)]
pub struct EnvSpec {
    pub version: u32,
    pub lock_time: u32,
    pub ix: u32,
    pub txid: Hash,
    pub genesis: Hash,
    pub script_cmr: Hash,
    pub control_block: Vec<u8>,
    pub inputs: Vec<InputSpec>,
    pub outputs: Vec<OutputSpec>,
}

pub struct PreparedEnv {
    pub name: &'static str,
    pub spec: EnvSpec,
    inputs: Vec<ElementsInputView>,
    outputs: Vec<ElementsOutputView>,
    data: Vec<Datum>,
    path: Vec<Hash>,
    leaf_version: u8,
    internal_key: Hash,
}

fn push_bytes_len(out: &mut Vec<u8>, data: &[u8]) {
    out.extend_from_slice(&(data.len() as u32).to_be_bytes());
    out.extend_from_slice(data);
}

fn push_opt_hash(out: &mut Vec<u8>, h: Option<Hash>) {
    match h {
        None => out.push(0),
        Some(bytes) => {
            out.push(1);
            out.extend_from_slice(&bytes);
        }
    }
}

fn push_raw_conf(out: &mut Vec<u8>, c: Confidential, even_prefix: u8) {
    match c {
        Confidential::None => out.push(0),
        Confidential::Explicit(x) => {
            out.push(1);
            out.push(0x01);
            out.extend_from_slice(&x);
        }
        Confidential::Blinded(odd, x) => {
            out.push(1);
            out.push(even_prefix | u8::from(odd));
            out.extend_from_slice(&x);
        }
    }
}

fn push_raw_amt(out: &mut Vec<u8>, a: Amount) {
    match a {
        Amount::None => out.push(0),
        Amount::Explicit(v) => {
            out.push(1);
            out.push(0x01);
            out.extend_from_slice(&v.to_be_bytes());
        }
        Amount::Blinded(odd, x) => {
            out.push(2);
            out.push(0x08 | u8::from(odd));
            out.extend_from_slice(&x);
        }
    }
}

impl EnvSpec {
    pub fn encode_binary(&self) -> Vec<u8> {
        let path_len = (self.control_block.len() - 33) / 32;
        assert_eq!(self.control_block.len(), 33 + 32 * path_len);

        let mut out = Vec::new();
        out.extend_from_slice(&self.version.to_be_bytes());
        out.extend_from_slice(&self.lock_time.to_be_bytes());
        out.extend_from_slice(&self.ix.to_be_bytes());
        out.extend_from_slice(&self.txid);
        out.extend_from_slice(&self.genesis);
        out.extend_from_slice(&self.script_cmr);
        out.push(path_len as u8);
        out.extend_from_slice(&self.control_block);
        out.extend_from_slice(&(self.inputs.len() as u32).to_be_bytes());
        out.extend_from_slice(&(self.outputs.len() as u32).to_be_bytes());

        for inp in &self.inputs {
            out.extend_from_slice(&inp.prev_txid);
            out.extend_from_slice(&inp.vout.to_be_bytes());
            out.extend_from_slice(&inp.sequence.to_be_bytes());
            push_opt_hash(&mut out, inp.pegin);
            match &inp.annex {
                None => out.push(0),
                Some(bytes) => {
                    out.push(1);
                    push_bytes_len(&mut out, bytes);
                }
            }
            push_bytes_len(&mut out, &inp.script_sig);
            push_raw_conf(&mut out, inp.txo_asset, 0x0a);
            push_raw_amt(&mut out, inp.txo_amount);
            push_bytes_len(&mut out, &inp.txo_script);
            out.extend_from_slice(&inp.issuance.blinding_nonce);
            out.extend_from_slice(&inp.issuance.asset_entropy);
            push_raw_amt(&mut out, inp.issuance.amount);
            push_raw_amt(&mut out, inp.issuance.inflation_keys);
            push_bytes_len(&mut out, &inp.issuance.amount_range_proof);
            push_bytes_len(&mut out, &inp.issuance.inflation_keys_range_proof);
        }

        for o in &self.outputs {
            push_raw_conf(&mut out, o.asset, 0x0a);
            push_raw_amt(&mut out, o.amount);
            push_raw_conf(&mut out, o.nonce, 0x02);
            push_bytes_len(&mut out, &o.script_pubkey);
            push_bytes_len(&mut out, &o.surjection_proof);
            push_bytes_len(&mut out, &o.range_proof);
        }

        out
    }
}

fn opt_hash(hash: Option<Hash>) -> OptHash {
    OptHash {
        present: hash.is_some(),
        digest: hash.unwrap_or([0; 32]),
    }
}

impl PreparedEnv {
    fn new(name: &'static str, spec: EnvSpec) -> Self {
        let mut path_buf = [[0_u8; 32]; 128];
        let (leaf_version, internal_key, depth) =
            parse_control_block(&spec.control_block, &mut path_buf).unwrap();
        let path = path_buf[..depth].to_vec();

        let inputs: Vec<ElementsInputView> = spec
            .inputs
            .iter()
            .map(|inp| {
                let base = BaseInputView {
                    prev_txid: inp.prev_txid,
                    vout: inp.vout,
                    sequence: inp.sequence,
                    script_sig_hash: hash_bytes(&inp.script_sig),
                    annex_hash: opt_hash(inp.annex.as_deref().map(hash_bytes)),
                    spent_script_hash: hash_bytes(&inp.txo_script),
                };
                let raw = RawIssuance {
                    blinding_nonce: inp.issuance.blinding_nonce,
                    asset_entropy: inp.issuance.asset_entropy,
                    amount: inp.issuance.amount,
                    inflation_keys: inp.issuance.inflation_keys,
                    amount_range_proof: &inp.issuance.amount_range_proof,
                    inflation_keys_range_proof: &inp.issuance.inflation_keys_range_proof,
                };
                prepare_input(
                    base,
                    opt_hash(inp.pegin),
                    inp.txo_asset,
                    inp.txo_amount,
                    &raw,
                )
            })
            .collect();

        let max_slots: usize = spec.outputs.iter().map(|o| o.script_pubkey.len()).sum();
        let mut data = vec![EMPTY_DATUM; max_slots];
        let mut used = 0;
        let outputs: Vec<ElementsOutputView> = spec
            .outputs
            .iter()
            .map(|o| {
                prepare_output(
                    o.asset,
                    o.amount,
                    o.nonce,
                    &o.script_pubkey,
                    &o.range_proof,
                    &o.surjection_proof,
                    &mut data,
                    &mut used,
                )
                .unwrap()
            })
            .collect();
        data.truncate(used);

        Self {
            name,
            spec,
            inputs,
            outputs,
            data,
            path,
            leaf_version,
            internal_key,
        }
    }

    pub fn with_run<R>(&self, f: impl FnOnce(&ElementsRun<'_>) -> R) -> R {
        let tx = ElementsTxView {
            header: HeaderView {
                version: self.spec.version,
                lock_time: self.spec.lock_time,
                txid: self.spec.txid,
            },
            inputs: &self.inputs,
            outputs: &self.outputs,
            data: &self.data,
        };
        let mut fees = vec![EMPTY_FEE; self.outputs.len()];
        let cache = prepare_elements_cache(&tx, &mut fees).unwrap();
        let tap = TapView {
            leaf_version: self.leaf_version,
            internal_key: self.internal_key,
            script_cmr: self.spec.script_cmr,
            path: &self.path,
        };
        let run = cache.run(&tap, self.spec.genesis, self.spec.ix).unwrap();
        f(&run)
    }
}

fn control_block(first_byte: u8, internal_key: Hash, path: &[Hash]) -> Vec<u8> {
    let mut out = Vec::with_capacity(33 + 32 * path.len());
    out.push(first_byte);
    out.extend_from_slice(&internal_key);
    for h in path {
        out.extend_from_slice(h);
    }
    out
}

/// Build an OP_RETURN script covering every push opcode (0x00..=0x4e) and numeric opcode (0x4f..=0x60).
fn full_null_data_script() -> Vec<u8> {
    let mut script = vec![0x6a];
    for op in 0..=0x60_u8 {
        script.push(op);
        let (len_bytes, n) = match op {
            0..=0x4b => (0, op as usize),
            0x4c => (1, 2),
            0x4d => (2, 257),
            0x4e => (4, 513),
            _ => continue,
        };
        script.extend_from_slice(&(n as u32).to_le_bytes()[..len_bytes]);
        script.extend(std::iter::repeat_n(op, n));
    }
    script
}

fn fee_asset_a() -> Hash {
    let mut a = [0x55_u8; 32];
    a[31] = 0x54;
    a
}

fn fee_asset_b() -> Hash {
    [0x55_u8; 32]
}

fn fee_asset_c() -> Hash {
    let mut c = [0x55_u8; 32];
    c[0] = 0x54;
    c
}

fn fee_asset_d() -> Hash {
    let mut d = [0x55_u8; 32];
    d[15] = 0x56;
    d
}

fn tx1_asset() -> Hash {
    unhex32("230f4f5d4b7c6fa845806ee4f67713459e1b69e8e60fcee2e4940c7a0d5de1b2")
}

fn build_rich_env(a: Hash, b: Hash, c: Hash, d: Hash) -> EnvSpec {
    let inputs = vec![
        InputSpec {
            pegin: Some([0x99; 32]),
            annex: Some(vec![0x50, 0x01, 0x02, 0x03]),
            script_sig: vec![0xaa, 0xbb],
            txo_script: vec![0x51, 0x20],
            issuance: IssuanceSpec {
                blinding_nonce: [0x01; 32],
                ..IssuanceSpec::none()
            },
            ..InputSpec::plain(
                [0x01; 32],
                7,
                0x0001_0009,
                Confidential::Explicit(a),
                Amount::Explicit(123_456),
            )
        },
        InputSpec {
            annex: Some(vec![0x50]),
            txo_script: vec![0x00, 0x14, 0x01, 0x02],
            issuance: IssuanceSpec {
                blinding_nonce: [0; 32],
                asset_entropy: unhex32(
                    "7cc58caf0abbe8f8303024e0cec06242d8ecf87aea820e67e112e82c870ff411",
                ),
                amount: Amount::Explicit(1_000),
                inflation_keys: Amount::Blinded(true, [0x46; 32]),
                amount_range_proof: vec![0xde, 0xad],
                inflation_keys_range_proof: vec![0xbe, 0xef, 0x01],
            },
            ..InputSpec::plain(
                unhex32("9f0b33d960801a245a8ecdc0323a218d819334c4ba5c9170d5f6467c774ce216"),
                0xca34_7ee4,
                0x0040_000c,
                Confidential::Blinded(true, [0x44; 32]),
                Amount::Blinded(false, [0x45; 32]),
            )
        },
        InputSpec {
            pegin: Some([0x98; 32]),
            script_sig: vec![0x00],
            issuance: IssuanceSpec {
                blinding_nonce: [0x77; 32],
                asset_entropy: [0x88; 32],
                amount: Amount::Blinded(true, [0x48; 32]),
                inflation_keys: Amount::None,
                amount_range_proof: vec![0x04, 0x05],
                inflation_keys_range_proof: vec![0x06],
            },
            ..InputSpec::plain(
                [0x02; 32],
                u32::MAX,
                0x8040_ffff,
                Confidential::Blinded(false, [0x47; 32]),
                Amount::Explicit(0),
            )
        },
        InputSpec {
            issuance: IssuanceSpec {
                blinding_nonce: [0; 32],
                asset_entropy: [0x12; 32],
                amount: Amount::None,
                inflation_keys: Amount::Explicit(42),
                ..IssuanceSpec::none()
            },
            ..InputSpec::plain([0x03; 32], 0, 0x0000_0003, Confidential::None, Amount::None)
        },
        InputSpec {
            issuance: IssuanceSpec {
                blinding_nonce: [0x91; 32],
                asset_entropy: [0x92; 32],
                amount: Amount::None,
                inflation_keys: Amount::Blinded(false, [0x93; 32]),
                amount_range_proof: vec![0xaa],
                inflation_keys_range_proof: vec![0xbb, 0xcc],
            },
            ..InputSpec::plain(
                [0x04; 32],
                1,
                0x8000_ffff,
                Confidential::Explicit(c),
                Amount::Explicit(5),
            )
        },
        InputSpec {
            issuance: IssuanceSpec {
                blinding_nonce: [0; 32],
                asset_entropy: [0x94; 32],
                amount: Amount::Blinded(false, [0x95; 32]),
                inflation_keys: Amount::Blinded(true, [0x96; 32]),
                amount_range_proof: vec![0x01, 0x02],
                inflation_keys_range_proof: vec![0x03, 0x04, 0x05],
            },
            ..InputSpec::plain(
                [0x05; 32],
                2,
                0x0000_0002,
                Confidential::Explicit(d),
                Amount::Explicit(9),
            )
        },
    ];

    let outputs = vec![
        OutputSpec {
            nonce: Confidential::Explicit([0x61; 32]),
            surjection_proof: vec![0x11],
            range_proof: vec![0x22],
            ..OutputSpec::plain(
                Confidential::Explicit(a),
                Amount::Explicit(50),
                full_null_data_script(),
            )
        },
        OutputSpec {
            nonce: Confidential::Blinded(false, [0x64; 32]),
            surjection_proof: vec![0x31, 0x32],
            range_proof: vec![0x41, 0x42, 0x43],
            ..OutputSpec::plain(
                Confidential::Blinded(false, [0x62; 32]),
                Amount::Blinded(true, [0x63; 32]),
                vec![0x6a],
            )
        },
        OutputSpec {
            nonce: Confidential::Blinded(true, [0x66; 32]),
            surjection_proof: vec![0x51],
            range_proof: vec![0x52],
            ..OutputSpec::plain(
                Confidential::Blinded(true, [0x65; 32]),
                Amount::Explicit(999),
                vec![0x6a, 0x00, 0x61],
            )
        },
        OutputSpec {
            surjection_proof: vec![0x53],
            range_proof: vec![0x54],
            ..OutputSpec::plain(
                Confidential::Explicit(b),
                Amount::Blinded(false, [0x67; 32]),
                vec![0x6a, 0x4c],
            )
        },
        OutputSpec::fee(a, 7),
        OutputSpec::fee(b, u64::MAX),
        OutputSpec::fee(a, 4),
        OutputSpec::fee(b, 3),
        // Leave amount absent on an empty script to test output_is_fee versus raw fee tallying.
        OutputSpec::plain(Confidential::Explicit(a), Amount::None, Vec::new()),
        OutputSpec::fee(d, 100),
        OutputSpec::fee(c, 25),
        OutputSpec::plain(
            Confidential::Explicit(c),
            Amount::Explicit(1),
            vec![
                0x6a, 0x4c, 0x00, 0x4d, 0x00, 0x00, 0x4e, 0x00, 0x00, 0x00, 0x00,
            ],
        ),
        OutputSpec::plain(
            Confidential::Explicit(c),
            Amount::Explicit(1),
            vec![0x6a, 0x4d, 0x01],
        ),
        OutputSpec::plain(
            Confidential::Explicit(c),
            Amount::Explicit(1),
            vec![0x6a, 0x4e, 0x01, 0x00, 0x00],
        ),
        OutputSpec::plain(
            Confidential::Explicit(c),
            Amount::Explicit(1),
            vec![0x6a, 0x02, 0xaa],
        ),
    ];

    EnvSpec {
        version: 2,
        lock_time: 499_999_999,
        ix: 1,
        txid: [0x11; 32],
        genesis: [0x22; 32],
        script_cmr: [0x33; 32],
        control_block: control_block(0xbf, unhex32(GX), &[[0xa1; 32], [0xa2; 32], [0xa3; 32]]),
        inputs,
        outputs,
    }
}

pub fn build_envs() -> Vec<PreparedEnv> {
    let tx1_internal = unhex32("00000000000000000000003b78ce563f89a0ed9414f5aa28ad0d96d6795f9c63");
    let tx1_cmr = unhex32("f3cd4537d7ebb201732203195b30b549b8dc0c2c6257b3a0d53bedb08ea02874");
    let tx1_genesis = unhex32("0f9188f13cb7b2c71f2a335e3a4fc328bf5beb436012afca590b1a11466e2206");
    let tx1_prev = unhex32("eb04b68e9a26d116046c76e8ff47332fb71dda90ff4bef5370f25226d3bc09fc");
    let tx1_txid = unhex32("db9a3de0b6b8cc741e4d6c8f19ce75ec0dfd0102db9cb5cd27a41a6691663a07");
    let a = fee_asset_a();
    let b = fee_asset_b();
    let c = fee_asset_c();
    let d = fee_asset_d();

    // Reproduce the upstream checkSigHashAllTx1 transaction fixture.
    let env0 = EnvSpec {
        version: 2,
        lock_time: 0,
        ix: 0,
        txid: tx1_txid,
        genesis: tx1_genesis,
        script_cmr: tx1_cmr,
        control_block: control_block(0xbe, tx1_internal, &[]),
        inputs: vec![InputSpec::plain(
            tx1_prev,
            0,
            0xffff_fffe,
            Confidential::Explicit(tx1_asset()),
            Amount::Explicit(0x0002_540b_e400),
        )],
        outputs: vec![
            OutputSpec::plain(
                Confidential::Explicit(tx1_asset()),
                Amount::Explicit(0x0002_540b_d71c),
                unhex("1976a91448633e2c0ee9495dd3f9c43732c47f4702a362c888ac"),
            ),
            OutputSpec::fee(tx1_asset(), 0xce4),
        ],
    };

    // Cover confidential fields, pegins, annexes, issuances, null-data opcodes, and fee wrapping.
    let env1 = build_rich_env(a, b, c, d);

    // Cover a final version-1 transaction at the exact 500_000_000 timestamp threshold.
    let env2 = EnvSpec {
        version: 1,
        lock_time: 500_000_000,
        ix: 0,
        txid: [0x21; 32],
        genesis: [0x22; 32],
        script_cmr: [0x23; 32],
        control_block: control_block(0xc0, unhex32(G2X), &[[0xb1; 32]]),
        inputs: vec![InputSpec {
            txo_script: vec![0x51],
            ..InputSpec::plain(
                [0x24; 32],
                1,
                u32::MAX,
                Confidential::Explicit(a),
                Amount::Explicit(1),
            )
        }],
        outputs: vec![OutputSpec::plain(
            Confidential::Explicit(a),
            Amount::Explicit(1),
            vec![0x51],
        )],
    };

    // Cover active timestamp lock, maximum relative locks, zero outputs, and path depth 128.
    let path128: Vec<Hash> = (0..128_u8)
        .map(|i| {
            let mut h = [i; 32];
            h[0] = i.wrapping_mul(17);
            h
        })
        .collect();
    let env3 = EnvSpec {
        version: 2,
        lock_time: 500_000_001,
        ix: 2,
        txid: [0x31; 32],
        genesis: [0x32; 32],
        script_cmr: [0x33; 32],
        control_block: control_block(0xbe, unhex32(G3X), &path128),
        inputs: vec![
            InputSpec::plain(
                [0x34; 32],
                0,
                u32::MAX,
                Confidential::Explicit(a),
                Amount::Explicit(10),
            ),
            InputSpec::plain(
                [0x35; 32],
                1,
                0x0040_ffff,
                Confidential::Explicit(b),
                Amount::Explicit(20),
            ),
            InputSpec {
                pegin: Some([0x37; 32]),
                annex: Some(vec![0x50, 0xff]),
                script_sig: vec![0x01, 0x02],
                txo_script: vec![0x52],
                issuance: IssuanceSpec {
                    blinding_nonce: [0x3a; 32],
                    asset_entropy: [0x3b; 32],
                    amount: Amount::Explicit(500),
                    ..IssuanceSpec::none()
                },
                ..InputSpec::plain(
                    [0x36; 32],
                    2,
                    0x0000_ffff,
                    Confidential::Blinded(false, [0x38; 32]),
                    Amount::Blinded(true, [0x39; 32]),
                )
            },
        ],
        outputs: Vec::new(),
    };

    // Cover version 0 with non-zero relative-lock sequences and absent asset and amount fields.
    let env4 = EnvSpec {
        version: 0,
        lock_time: 0,
        ix: 0,
        txid: [0; 32],
        genesis: [0xff; 32],
        script_cmr: [0x44; 32],
        control_block: control_block(0xbe, tx1_internal, &[]),
        inputs: vec![
            InputSpec::plain([0; 32], 0, 0x0000_0005, Confidential::None, Amount::None),
            InputSpec::plain(
                [0x41; 32],
                1,
                0x0040_0007,
                Confidential::Explicit(a),
                Amount::Explicit(1),
            ),
        ],
        outputs: vec![OutputSpec::plain(
            Confidential::None,
            Amount::None,
            Vec::new(),
        )],
    };

    vec![
        PreparedEnv::new("tx1_canonical", env0),
        PreparedEnv::new("rich_confidential_issuance_nulldata", env1),
        PreparedEnv::new("timelock_final_v1", env2),
        PreparedEnv::new("timelock_nonfinal_v2_path128", env3),
        PreparedEnv::new("version0_none_fields", env4),
    ]
}

fn push_conf_bits(b: &mut BitBuf, conf: Confidential, dirty_explicit_pad: bool) {
    match conf {
        Confidential::Explicit(x) => {
            b.push_bit(true);
            b.push_bit(dirty_explicit_pad);
            b.push_bytes(&x);
        }
        Confidential::Blinded(odd, x) => {
            b.push_bit(false);
            b.push_bit(odd);
            b.push_bytes(&x);
        }
        Confidential::None => {
            b.push_bit(false);
            b.push_bit(false);
            b.push_bytes(&[0; 32]);
        }
    }
}

fn push_amt_bits(b: &mut BitBuf, amt: Amount, dirty_explicit_pad: bool) {
    match amt {
        Amount::Explicit(v) => {
            b.push_bit(true);
            for _ in 0..193 {
                b.push_bit(dirty_explicit_pad);
            }
            b.push_bits(v, 64);
        }
        Amount::Blinded(odd, x) => {
            b.push_bit(false);
            b.push_bit(odd);
            b.push_bytes(&x);
        }
        Amount::None => panic!("Amount::None has no Conf TWO^64 wire encoding"),
    }
}

fn outpoint_hash_vectors(rng: &mut Rng) -> Vec<(usize, Vec<u8>)> {
    let iv = sha256::state_to_bytes(sha256::IV);
    let max_blocks = (1_u64 << 55) - 1;
    let buf: Vec<u8> = (0..63).map(|i| (i * 7 + 1) as u8).collect();
    let txid = rng.next_bytes::<32>();
    let pegin = [0xab; 32];
    let dirty = [0xa5; 32];

    let mut out = Vec::new();
    let mut emit = |ctx_len: usize,
                    blocks: u64,
                    pad: u8,
                    has_pegin: bool,
                    pegin_bytes: [u8; 32],
                    vout: u32| {
        let mut b = BitBuf::new();
        push_ctx8(&mut b, &buf[..ctx_len], blocks, iv, pad);
        b.push_bit(has_pegin);
        b.push_bytes(&pegin_bytes);
        b.push_bytes(&txid);
        b.push_bits(u64::from(vout), 32);
        out.push((0, b.into_bytes(1375)));
    };

    // Cover absent pegin with dirty payload, present pegin, and exact 2^61 - 1 limits.
    emit(0, 0, 0x00, false, dirty, 0);
    emit(31, 1, 0xa5, true, pegin, 0x1122_3344);
    emit(26, max_blocks, 0x5a, false, dirty, u32::MAX);
    emit(58, max_blocks - 1, 0xff, true, pegin, 1);

    // Cover read overflow and exact 2^61 overflow for both pegin branches.
    emit(0, 1_u64 << 55, 0x00, false, [0; 32], 0);
    emit(27, max_blocks, 0x00, false, [0; 32], 0);
    emit(59, max_blocks - 1, 0x00, true, pegin, 0);
    out
}

fn asset_amount_hash_vectors(rng: &mut Rng) -> Vec<(usize, Vec<u8>)> {
    let iv = sha256::state_to_bytes(sha256::IV);
    let max_blocks = (1_u64 << 55) - 1;
    let buf: Vec<u8> = (0..63).map(|i| (i * 13 + 5) as u8).collect();
    let a = rng.next_bytes::<32>();
    let v = rng.next_bytes::<32>();

    let mut out = Vec::new();
    let mut emit =
        |ctx_len: usize, blocks: u64, pad: u8, asset: Confidential, amt: Amount, dirty: bool| {
            let mut b = BitBuf::new();
            push_ctx8(&mut b, &buf[..ctx_len], blocks, iv, pad);
            push_conf_bits(&mut b, asset, dirty);
            push_amt_bits(&mut b, amt, dirty);
            out.push((0, b.into_bytes(1346)));
        };

    // Cover all prefix combinations, dirty explicit padding, and exact 2^61 - 1 limits.
    emit(
        0,
        0,
        0xa5,
        Confidential::Explicit(a),
        Amount::Explicit(0x0102_0304_0506_0708),
        true,
    );
    emit(
        15,
        2,
        0x00,
        Confidential::Blinded(false, a),
        Amount::Blinded(true, v),
        false,
    );
    emit(
        40,
        3,
        0xff,
        Confidential::Blinded(true, a),
        Amount::Blinded(false, v),
        false,
    );
    emit(
        63,
        0,
        0x00,
        Confidential::Explicit(a),
        Amount::Blinded(false, v),
        true,
    );
    emit(
        0,
        0,
        0x00,
        Confidential::Blinded(true, a),
        Amount::Explicit(u64::MAX),
        true,
    );
    emit(
        21,
        max_blocks,
        0x00,
        Confidential::Explicit(a),
        Amount::Explicit(1),
        false,
    );
    emit(
        61,
        max_blocks - 1,
        0x00,
        Confidential::Blinded(false, a),
        Amount::Blinded(true, v),
        false,
    );

    // Cover read overflow and exact 2^61 overflow for 42-byte and 66-byte appends.
    emit(
        0,
        1_u64 << 55,
        0x00,
        Confidential::Explicit(a),
        Amount::Explicit(0),
        false,
    );
    emit(
        22,
        max_blocks,
        0x00,
        Confidential::Explicit(a),
        Amount::Explicit(1),
        false,
    );
    emit(
        62,
        max_blocks - 1,
        0x00,
        Confidential::Blinded(false, a),
        Amount::Blinded(true, v),
        false,
    );
    out
}

fn nonce_hash_vectors(rng: &mut Rng) -> Vec<(usize, Vec<u8>)> {
    let iv = sha256::state_to_bytes(sha256::IV);
    let max_blocks = (1_u64 << 55) - 1;
    let buf: Vec<u8> = (0..63).map(|i| (i * 9 + 2) as u8).collect();
    let n = rng.next_bytes::<32>();

    let mut out = Vec::new();
    let mut emit = |ctx_len: usize, blocks: u64, pad: u8, nonce: Confidential, dirty: bool| {
        let mut b = BitBuf::new();
        push_ctx8(&mut b, &buf[..ctx_len], blocks, iv, pad);
        match nonce {
            Confidential::None => {
                b.push_bit(false);
                b.push_bit(dirty);
                b.push_bit(dirty);
                b.push_bytes(&if dirty { [0xff; 32] } else { [0; 32] });
            }
            other => {
                b.push_bit(true);
                push_conf_bits(&mut b, other, dirty);
            }
        }
        out.push((0, b.into_bytes(1089)));
    };

    emit(0, 0, 0xa5, Confidential::None, true);
    emit(10, 1, 0x00, Confidential::Explicit(n), true);
    emit(50, 2, 0xff, Confidential::Blinded(false, n), false);
    emit(63, 0, 0x00, Confidential::Blinded(true, n), false);
    emit(62, max_blocks, 0x00, Confidential::None, false);
    emit(30, max_blocks, 0x00, Confidential::Explicit(n), false);

    // Cover read overflow and exact 2^61 overflow for 1-byte and 33-byte appends.
    emit(0, 1_u64 << 55, 0x00, Confidential::None, false);
    emit(63, max_blocks, 0x00, Confidential::None, false);
    emit(31, max_blocks, 0x00, Confidential::Explicit(n), false);
    out
}

fn annex_hash_vectors(rng: &mut Rng) -> Vec<(usize, Vec<u8>)> {
    let iv = sha256::state_to_bytes(sha256::IV);
    let max_blocks = (1_u64 << 55) - 1;
    let buf: Vec<u8> = (0..63).map(|i| (i * 5 + 4) as u8).collect();
    let h = rng.next_bytes::<32>();

    let mut out = Vec::new();
    let mut emit = |ctx_len: usize, blocks: u64, pad: u8, present: bool, digest: [u8; 32]| {
        let mut b = BitBuf::new();
        push_ctx8(&mut b, &buf[..ctx_len], blocks, iv, pad);
        b.push_bit(present);
        b.push_bytes(&digest);
        out.push((0, b.into_bytes(1087)));
    };

    emit(0, 0, 0xa5, false, [0xa5; 32]);
    emit(40, 1, 0x00, true, h);
    emit(62, max_blocks, 0x00, false, [0; 32]);
    emit(30, max_blocks, 0x00, true, h);

    // Cover read overflow and exact 2^61 overflow for 1-byte and 33-byte appends.
    emit(0, 1_u64 << 55, 0x00, false, [0; 32]);
    emit(63, max_blocks, 0x00, false, [0; 32]);
    emit(31, max_blocks, 0x00, true, h);
    out
}

fn indexed_u32_vectors(
    envs: &[PreparedEnv],
    count: impl Fn(&PreparedEnv) -> usize,
) -> Vec<(usize, Vec<u8>)> {
    let mut out = Vec::new();
    for (e, env) in envs.iter().enumerate() {
        let n = count(env) as u32;
        for i in 0..=n {
            out.push((e, i.to_be_bytes().to_vec()));
        }
        out.push((e, u32::MAX.to_be_bytes().to_vec()));
    }
    out
}

/// Emit `(env_id, input_bytes)` pairs for any Elements extension jet (`id >= 368`).
pub fn elements_vectors(id: u32, envs: &[PreparedEnv], rng: &mut Rng) -> Vec<(usize, Vec<u8>)> {
    let all_envs_unit = || (0..envs.len()).map(|e| (e, Vec::new())).collect();

    match id {
        JET_OUTPOINT_HASH => outpoint_hash_vectors(rng),
        JET_ASSET_AMOUNT_HASH => asset_amount_hash_vectors(rng),
        JET_NONCE_HASH => nonce_hash_vectors(rng),
        JET_ANNEX_HASH => annex_hash_vectors(rng),
        JET_BUILD_TAPLEAF_SIMPLICITY => vec![
            (0, [0_u8; 32].to_vec()),
            (0, [0xff_u8; 32].to_vec()),
            (0, envs[0].spec.script_cmr.to_vec()),
            (0, rng.next_bytes::<32>().to_vec()),
        ],
        JET_BUILD_TAPBRANCH => {
            let a = [0x10_u8; 32];
            let mut a_hi = a;
            a_hi[31] = 0x11;
            let mut a_msb = a;
            a_msb[0] = 0x11;
            let (z, m) = ([0_u8; 32], [0xff_u8; 32]);
            let (r1, r2) = (rng.next_bytes::<32>(), rng.next_bytes::<32>());
            [
                (a, a),
                (a, a_hi),
                (a_hi, a),
                (a, a_msb),
                (a_msb, a),
                (z, m),
                (m, z),
                (r1, r2),
                (r2, r1),
            ]
            .into_iter()
            .map(|(x, y)| (0, [x, y].concat()))
            .collect()
        }
        JET_BUILD_TAPTWEAK => {
            let (gx, g2x, g3x, p) = (unhex32(GX), unhex32(G2X), unhex32(G3X), unhex32(FIELD_P));
            let mut five = [0_u8; 32];
            five[31] = 5;
            let r = rng.next_bytes::<32>();
            [
                // Exercise valid x-only pubkeys with both even and odd tweaked-point y-parities.
                (gx, [0; 32]),
                (gx, [1; 32]),
                (gx, [2; 32]),
                (gx, [0xff; 32]),
                (g2x, envs[0].spec.script_cmr),
                (g3x, r),
                (envs[0].internal_key, r),
                (envs[0].internal_key, [0; 32]),
                // Exercise failing pubkeys at or above p and non-curve x-coordinates.
                (p, [0; 32]),
                ([0xff; 32], [0; 32]),
                ([0; 32], [0; 32]),
                (five, [0; 32]),
            ]
            .into_iter()
            .map(|(k, root)| (0, [k, root].concat()))
            .collect()
        }
        JET_CALCULATE_ISSUANCE_ENTROPY => {
            let txid = unhex32("9f0b33d960801a245a8ecdc0323a218d819334c4ba5c9170d5f6467c774ce216");
            let contract =
                unhex32("7cc58caf0abbe8f8303024e0cec06242d8ecf87aea820e67e112e82c870ff411");
            [
                (txid, 0xca34_7ee4_u32, contract),
                ([0; 32], 0, [0; 32]),
                ([0xff; 32], u32::MAX, [0xff; 32]),
                (rng.next_bytes::<32>(), 1, rng.next_bytes::<32>()),
            ]
            .into_iter()
            .map(|(t, vout, c)| {
                let mut b = Vec::with_capacity(68);
                b.extend_from_slice(&t);
                b.extend_from_slice(&vout.to_be_bytes());
                b.extend_from_slice(&c);
                (0, b)
            })
            .collect()
        }
        JET_CALCULATE_ASSET | JET_CALCULATE_EXPLICIT_TOKEN | JET_CALCULATE_CONFIDENTIAL_TOKEN => {
            let entropy =
                unhex32("3ef86c056d99e1040240b18713f1d03170a3d638aba4c37b8940f7ad0c8850e0");
            vec![
                (0, [0_u8; 32].to_vec()),
                (0, [0xff_u8; 32].to_vec()),
                (0, entropy.to_vec()),
                (0, rng.next_bytes::<32>().to_vec()),
            ]
        }

        // Run every zero-input environment jet across all five transaction environments.
        JET_SIG_ALL_HASH..=JET_INPUT_UTXOS_HASH
        | JET_OUTPUT_AMOUNTS_HASH..=JET_OUTPUT_SURJECTION_PROOFS_HASH
        | JET_INPUT_OUTPOINTS_HASH..=JET_INPUT_SCRIPT_SIGS_HASH
        | JET_ISSUANCE_ASSET_AMOUNTS_HASH..=JET_ISSUANCE_BLINDING_ENTROPY_HASH
        | JET_INPUT_AMOUNTS_HASH..=JET_TAPPATH_HASH
        | JET_TX_LOCK_HEIGHT..=JET_TX_IS_FINAL
        | JET_LBTC_ASSET..=JET_LOCK_TIME
        | JET_CURRENT_PEGIN..=JET_CURRENT_ISSUANCE_TOKEN_PROOF
        | JET_TAPLEAF_VERSION
        | JET_VERSION..=JET_TRANSACTION_ID => all_envs_unit(),

        // Exercise lock-check jets across explicit accepting and rejecting boundary values.
        JET_CHECK_LOCK_HEIGHT => [
            (0, 0_u32),
            (0, 1),
            (1, 0),
            (1, 499_999_998),
            (1, 499_999_999),
            (1, 500_000_000),
            (1, u32::MAX),
            (2, 0),
            (2, 1),
            (3, 0),
            (3, 1),
        ]
        .into_iter()
        .map(|(e, v)| (e, v.to_be_bytes().to_vec()))
        .collect(),
        JET_CHECK_LOCK_TIME => [
            (1, 0_u32),
            (1, 1),
            (1, 500_000_000),
            (2, 0),
            (2, 500_000_000),
            (3, 0),
            (3, 500_000_000),
            (3, 500_000_001),
            (3, 500_000_002),
            (3, u32::MAX),
        ]
        .into_iter()
        .map(|(e, v)| (e, v.to_be_bytes().to_vec()))
        .collect(),
        JET_BROKEN_DO_NOT_USE_CHECK_LOCK_DISTANCE => [
            (1, 0_u16),
            (1, 9),
            (1, 10),
            (1, u16::MAX),
            (2, 0),
            (2, 1),
            (3, 0),
            (3, u16::MAX),
            (4, 0),
            (4, 1),
        ]
        .into_iter()
        .map(|(e, v)| (e, v.to_be_bytes().to_vec()))
        .collect(),
        JET_BROKEN_DO_NOT_USE_CHECK_LOCK_DURATION => [
            (1, 0_u16),
            (1, 12),
            (1, 13),
            (1, u16::MAX),
            (2, 0),
            (2, 1),
            (3, 0),
            (3, u16::MAX),
            (4, 0),
            (4, 1),
        ]
        .into_iter()
        .map(|(e, v)| (e, v.to_be_bytes().to_vec()))
        .collect(),

        // Cover every in-bounds index, the first out-of-bounds index, and u32::MAX.
        JET_INPUT_HASH
        | JET_ISSUANCE_HASH
        | JET_INPUT_UTXO_HASH
        | JET_ISSUANCE..=JET_ISSUANCE_ENTROPY
        | JET_INPUT_PEGIN..=JET_ISSUANCE_TOKEN_PROOF => {
            indexed_u32_vectors(envs, |env| env.spec.inputs.len())
        }
        JET_OUTPUT_HASH
        | JET_OUTPUT_ASSET..=JET_OUTPUT_SCRIPT_HASH
        | JET_OUTPUT_IS_FEE..=JET_OUTPUT_RANGE_PROOF => {
            indexed_u32_vectors(envs, |env| env.spec.outputs.len())
        }

        // Cover all 97 valid null-data opcodes plus empty, malformed, and out-of-bounds pairs.
        JET_OUTPUT_NULL_DATUM => {
            let pair = |i: u32, j: u32| [i.to_be_bytes(), j.to_be_bytes()].concat();
            let mut out: Vec<(usize, Vec<u8>)> = (0..=97_u32).map(|j| (1, pair(0, j))).collect();
            out.push((1, pair(0, u32::MAX)));
            for (i, j) in [
                (1, 0),
                (1, 1),
                (2, 0),
                (3, 0),
                (4, 0),
                (8, 0),
                (11, 0),
                (11, 1),
                (11, 2),
                (11, 3),
                (12, 0),
                (13, 0),
                (14, 0),
                (15, 0),
                (u32::MAX, 0),
            ] {
                out.push((1, pair(i, j)));
            }
            out.extend([(0, pair(0, 0)), (0, pair(2, 0)), (3, pair(0, 0))]);
            out
        }

        JET_TOTAL_FEE => {
            let mut out = vec![(0, tx1_asset().to_vec()), (0, [0; 32].to_vec())];
            for key in [
                fee_asset_a(),
                fee_asset_b(),
                fee_asset_c(),
                fee_asset_d(),
                tx1_asset(),
                [0; 32],
                [0xff; 32],
            ] {
                out.push((1, key.to_vec()));
            }
            out.extend([(3, fee_asset_a().to_vec()), (4, [0; 32].to_vec())]);
            out
        }

        JET_TAPPATH => {
            let mut out = Vec::new();
            for i in [0_u8, 1, 255] {
                out.push((0, vec![i]));
                out.push((2, vec![i]));
            }
            for i in [0_u8, 1, 2, 3, 4, 128, 255] {
                out.push((1, vec![i]));
            }
            for i in [0_u8, 1, 63, 127, 128, 129, 255] {
                out.push((3, vec![i]));
            }
            out
        }

        _ => panic!("unhandled Elements jet {id}"),
    }
}
