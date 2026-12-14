//! Emit wire codes, Elements environments, and frame executions from rust4simplicity.
mod core_cases;
mod elements_cases;
mod secp_cases;

use std::io::{self, Read};

use simplicity::jet::{Elements, Jet};
use simplicity::{BitIter, CommitNode};
use simplicity_core::codec::{BitWriter, encode_elements_jet_code};
use simplicity_core::jets::core::{
    CORE_JET_COUNT, core_jet_in_bits, core_jet_out_bits, exec_core_jet,
};
use simplicity_core::jets::elements::{
    ELEMENTS_JET_CMRS, ELEMENTS_JET_COSTS, ELEMENTS_JET_COUNT, ElementsRun, elements_jet_in_bits,
    elements_jet_out_bits, exec_elements_jet,
};
use simplicity_core::jets::{JetError, read_bit, write_bit};

pub struct Rng(u64);

impl Rng {
    fn new(seed: u64) -> Self {
        Self(seed)
    }

    pub fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }

    pub fn next_u32(&mut self) -> u32 {
        (self.next_u64() >> 32) as u32
    }

    pub fn next_bytes<const N: usize>(&mut self) -> [u8; N] {
        let mut out = [0_u8; N];
        let mut i = 0;
        while i < N {
            let chunk = self.next_u64().to_be_bytes();
            let take = (N - i).min(8);
            out[i..i + take].copy_from_slice(&chunk[..take]);
            i += take;
        }
        out
    }
}

pub struct BitBuf {
    bytes: Vec<u8>,
    len: u32,
}

impl BitBuf {
    pub fn new() -> Self {
        Self {
            bytes: Vec::new(),
            len: 0,
        }
    }

    pub fn push_bit(&mut self, bit: bool) {
        let pos = self.len;
        if pos % 8 == 0 {
            self.bytes.push(0);
        }
        if bit {
            let byte = (pos / 8) as usize;
            self.bytes[byte] |= 1_u8 << (7 - pos % 8);
        }
        self.len += 1;
    }

    pub fn push_bits(&mut self, val: u64, width: u32) {
        assert!(width <= 64);
        for shift in (0..width).rev() {
            self.push_bit(((val >> shift) & 1) != 0);
        }
    }

    pub fn push_bytes(&mut self, data: &[u8]) {
        if self.len % 8 == 0 {
            self.bytes.extend_from_slice(data);
            self.len += (data.len() * 8) as u32;
            return;
        }
        for &byte in data {
            self.push_bits(u64::from(byte), 8);
        }
    }

    pub fn push_buf(&mut self, other: &Self) {
        for pos in 0..other.len {
            let bit = (other.bytes[(pos / 8) as usize] >> (7 - pos % 8)) & 1 != 0;
            self.push_bit(bit);
        }
    }

    pub fn into_bytes(self, expected_bits: u32) -> Vec<u8> {
        assert_eq!(self.len, expected_bits);
        assert_eq!(self.bytes.len(), expected_bits.div_ceil(8) as usize);
        if expected_bits % 8 != 0 {
            let unused_mask = (1_u8 << (8 - expected_bits % 8)) - 1;
            assert_eq!(self.bytes.last().copied().unwrap() & unused_mask, 0);
        }
        self.bytes
    }
}

pub fn push_ctx8(b: &mut BitBuf, buf: &[u8], blocks: u64, midstate: [u8; 32], pad: u8) {
    assert!(buf.len() <= 63);
    let mut rem = buf.len();
    let mut off = 0;
    for chunk in [32_usize, 16, 8, 4, 2, 1] {
        if rem >= chunk {
            b.push_bit(true);
            b.push_bytes(&buf[off..off + chunk]);
            off += chunk;
            rem -= chunk;
        } else {
            b.push_bit(false);
            for _ in 0..chunk {
                b.push_bytes(&[pad]);
            }
        }
    }
    b.push_bits(blocks, 64);
    b.push_bytes(&midstate);
}

pub fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

pub fn unhex(s: &str) -> Vec<u8> {
    assert_eq!(s.len() % 2, 0);
    s.as_bytes()
        .chunks_exact(2)
        .map(|pair| {
            let text = std::str::from_utf8(pair).unwrap();
            u8::from_str_radix(text, 16).unwrap()
        })
        .collect()
}

pub fn unhex32(s: &str) -> [u8; 32] {
    unhex(s).try_into().unwrap()
}

fn format_input(bytes: &[u8]) -> String {
    if bytes.is_empty() {
        "-".into()
    } else {
        hex(bytes)
    }
}

fn check_unaligned_rust(
    id: u32,
    in_bits: u32,
    out_bits: u32,
    input: &[u8],
    env: Option<&ElementsRun<'_>>,
    aligned: &str,
) {
    let r = 3_u32;
    let w = r + in_bits + 5;
    let total_bits = w + out_bits + 7;
    let mut cells = vec![0xa5_u8; total_bits.div_ceil(8) as usize];

    for i in 0..in_bits {
        let bit = (input[(i / 8) as usize] >> (7 - i % 8)) & 1;
        write_bit(&mut cells, r + i, bit).unwrap();
    }
    for i in 0..out_bits {
        write_bit(&mut cells, w + i, 0).unwrap();
    }
    let before = cells.clone();

    let res = match env {
        None => exec_core_jet(id, &mut cells, r, w),
        Some(run) => exec_elements_jet(id, &mut cells, r, w, run),
    };

    let actual = match res {
        Ok(written) if written == out_bits => {
            for pos in (0..w).chain((w + out_bits)..(cells.len() as u32 * 8)) {
                assert_eq!(
                    read_bit(&cells, pos).unwrap(),
                    read_bit(&before, pos).unwrap(),
                    "jet {id} modified bit {pos} outside [{w}, {})",
                    w + out_bits
                );
            }
            let mut out = BitBuf::new();
            for i in 0..out_bits {
                out.push_bit(read_bit(&cells, w + i).unwrap() != 0);
            }
            format!("ok:{}", hex(&out.into_bytes(out_bits)))
        }
        Err(JetError::Failed) => {
            assert_eq!(cells, before, "jet {id} mutated unaligned cells on failure");
            "reject".into()
        }
        unexpected => panic!("unexpected unaligned result for jet {id}: {unexpected:?}"),
    };

    assert_eq!(actual, aligned, "jet {id} unaligned result drifted");
}

fn run_rust(
    id: u32,
    in_bits: u32,
    out_bits: u32,
    input: &[u8],
    env: Option<&ElementsRun<'_>>,
) -> String {
    let in_bytes = in_bits.div_ceil(8) as usize;
    let out_bytes = out_bits.div_ceil(8) as usize;
    assert_eq!(input.len(), in_bytes);

    let mut cells = vec![0_u8; in_bytes + out_bytes + 1];
    cells[..in_bytes].copy_from_slice(input);
    cells[in_bytes + out_bytes] = 0xa5;
    let w = (in_bytes * 8) as u32;

    let res = match env {
        None => exec_core_jet(id, &mut cells, 0, w),
        Some(run) => exec_elements_jet(id, &mut cells, 0, w, run),
    };

    assert_eq!(&cells[..in_bytes], input, "jet {id} mutated input cells");
    assert_eq!(cells[in_bytes + out_bytes], 0xa5, "jet {id} overran guard");

    let aligned = match res {
        Ok(written) if written == out_bits => {
            let out = &cells[in_bytes..in_bytes + out_bytes];
            if out_bits % 8 != 0 {
                let unused_mask = (1_u8 << (8 - out_bits % 8)) - 1;
                assert_eq!(
                    out[out_bytes - 1] & unused_mask,
                    0,
                    "jet {id} wrote past out_bits"
                );
            }
            format!("ok:{}", hex(out))
        }
        Err(JetError::Failed) => {
            assert!(
                cells[in_bytes..in_bytes + out_bytes]
                    .iter()
                    .all(|&b| b == 0),
                "jet {id} mutated output on failure"
            );
            "reject".into()
        }
        unexpected => panic!("unexpected result for jet {id}: {unexpected:?}"),
    };

    check_unaligned_rust(id, in_bits, out_bits, input, env, &aligned);
    aligned
}

fn main() {
    if std::env::args().nth(1).as_deref() == Some("cmr") {
        let mut bytes = Vec::new();
        io::stdin().read_to_end(&mut bytes).unwrap();
        let root = CommitNode::decode::<_, Elements>(BitIter::from(bytes)).unwrap();
        println!("{}", root.cmr());
        return;
    }

    let envs = elements_cases::build_envs();
    for (idx, env) in envs.iter().enumerate() {
        println!("env {idx} {} {}", env.name, hex(&env.spec.encode_binary()));
    }

    let mut rng = Rng::new(0x2545_f491_4f6c_dd1d);
    for id in 0..ELEMENTS_JET_COUNT {
        let id_u32 = id as u32;
        let mut code = [0_u8; 8];
        let mut writer = BitWriter::new(0);
        encode_elements_jet_code(&mut writer, &mut code, id_u32).unwrap();
        let jet = Elements::decode(&mut BitIter::from(code.to_vec())).unwrap();
        let name = jet.to_string();
        let cmr = hex(&ELEMENTS_JET_CMRS[id]);
        let cost = ELEMENTS_JET_COSTS[id];
        let in_bits = elements_jet_in_bits(id_u32).unwrap();
        let out_bits = elements_jet_out_bits(id_u32).unwrap();
        assert_eq!(jet.cmr().to_string(), cmr);
        if id < CORE_JET_COUNT {
            assert_eq!(core_jet_in_bits(id_u32).unwrap(), in_bits);
            assert_eq!(core_jet_out_bits(id_u32).unwrap(), out_bits);
        }

        println!(
            "jet {id} {name} {} {} {cmr} {cost} {in_bits} {out_bits}",
            writer.pos,
            hex(&code)
        );

        if id < CORE_JET_COUNT {
            let suite = if core_cases::is_legacy_scalar(&name) {
                "legacy"
            } else {
                "core"
            };
            for input in core_cases::core_vectors(id_u32, &name, in_bits, &mut rng) {
                let result = run_rust(id_u32, in_bits, out_bits, &input, None);
                println!("run {suite} - {} {result}", format_input(&input));
            }
        } else {
            let mut by_env: Vec<Vec<Vec<u8>>> = (0..envs.len()).map(|_| Vec::new()).collect();
            for (env_id, input) in elements_cases::elements_vectors(id_u32, &envs, &mut rng) {
                by_env[env_id].push(input);
            }
            for (env_id, inputs) in by_env.into_iter().enumerate() {
                if inputs.is_empty() {
                    continue;
                }
                envs[env_id].with_run(|run| {
                    for input in inputs {
                        let result = run_rust(id_u32, in_bits, out_bits, &input, Some(run));
                        println!("run elements {env_id} {} {result}", format_input(&input));
                    }
                });
            }
        }
    }
}
