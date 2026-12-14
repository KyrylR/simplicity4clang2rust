//! Deterministic execution vectors for non-secp256k1 Core jets and dispatch for all 368 Core jets.
use std::collections::BTreeSet;

use simplicity_core::jets::core::*;
use simplicity_core::sha256;

use crate::{BitBuf, Rng, push_ctx8, secp_cases};

pub fn is_legacy_scalar(name: &str) -> bool {
    let family = name.rsplit_once('_').map_or(name, |(prefix, _)| prefix);
    matches!(
        family,
        "eq" | "lt" | "le" | "min" | "max" | "add" | "subtract" | "div_mod" | "verify"
    ) && name != "eq_256"
}

/// Emit the exact preserved 34-jet legacy scalar suite (7,222 vectors).
pub fn legacy_scalar_vectors(input_bits: u32) -> Vec<Vec<u8>> {
    let mut seed = 0xa21d_99cd_u64;
    let mut samples = vec![0, 1, 2, u64::MAX - 1, u64::MAX, 1 << 63];
    for _ in 0..10 {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
        samples.push(seed);
    }

    let width = input_bits / 2;
    let mask = (1_u128 << width) - 1;
    let cases = samples.iter().flat_map(|&x| {
        samples
            .iter()
            .map(move |&y| ((u128::from(x) & mask) << width) | (u128::from(y) & mask))
    });
    let inputs: BTreeSet<u128> = if input_bits == 1 {
        [0, 1].into()
    } else {
        cases.collect()
    };

    let byte_len = input_bits.div_ceil(8) as usize;
    inputs
        .into_iter()
        .map(|value| (value << (128 - input_bits)).to_be_bytes()[..byte_len].to_vec())
        .collect()
}

fn width_mask(width: u32) -> u64 {
    if width >= 64 {
        u64::MAX
    } else {
        (1_u64 << width) - 1
    }
}

fn word_edges(width: u32, rng: &mut Rng, extra: usize) -> Vec<u64> {
    let mask = width_mask(width);
    let msb = 1_u64 << (width - 1);
    let mut out = vec![
        0,
        1,
        2,
        3 & mask,
        7 & mask,
        msb.wrapping_sub(1) & mask,
        msb,
        msb.wrapping_add(1) & mask,
        mask.wrapping_sub(2) & mask,
        mask.wrapping_sub(1) & mask,
        mask,
        0x5555_5555_5555_5555 & mask,
        0xaaaa_aaaa_aaaa_aaaa & mask,
    ];
    for _ in 0..extra {
        out.push(rng.next_u64() & mask);
    }
    let set: BTreeSet<u64> = out.into_iter().collect();
    set.into_iter().collect()
}

fn exhaustive_bits(bits: u32) -> Vec<Vec<u8>> {
    (0..(1_u64 << bits))
        .map(|v| {
            let mut b = BitBuf::new();
            b.push_bits(v, bits);
            b.into_bytes(bits)
        })
        .collect()
}

fn pack_words(carry: Option<bool>, width: u32, words: &[u64], expected: u32) -> Vec<u8> {
    let mut b = BitBuf::new();
    if let Some(c) = carry {
        b.push_bit(c);
    }
    for &w in words {
        b.push_bits(w, width);
    }
    b.into_bytes(expected)
}

fn word_vectors(name: &str, in_bits: u32, rng: &mut Rng) -> Option<Vec<Vec<u8>>> {
    if in_bits == 0 {
        return Some(vec![Vec::new()]);
    }
    if in_bits <= 3 {
        return Some(exhaustive_bits(in_bits));
    }

    let (op, width_str) = name.rsplit_once('_')?;
    let width: u32 = width_str.parse().ok()?;
    if !matches!(width, 8 | 16 | 32 | 64) {
        return None;
    }

    let mask = width_mask(width);
    let msb = 1_u64 << (width - 1);

    match op {
        "complement" | "some" | "all" | "is_zero" | "is_one" | "negate" | "increment"
        | "decrement" => Some(
            word_edges(width, rng, 5)
                .into_iter()
                .map(|x| pack_words(None, width, &[x], in_bits))
                .collect(),
        ),
        "full_increment" | "full_decrement" => {
            let vals = [0, 1, 2, msb - 1, msb, mask - 1, mask, rng.next_u64() & mask];
            let mut out = Vec::new();
            for c in [false, true] {
                for x in vals {
                    out.push(pack_words(Some(c), width, &[x], in_bits));
                }
            }
            Some(out)
        }
        "and" | "or" | "xor" | "multiply" | "divide" | "modulo" | "divides" => {
            let vals = [
                0,
                1,
                2,
                7 & mask,
                msb,
                mask - 1,
                mask,
                rng.next_u64() & mask,
            ];
            let mut out = Vec::new();
            for x in vals {
                for y in vals {
                    out.push(pack_words(None, width, &[x, y], in_bits));
                }
            }
            Some(out)
        }
        "full_add" | "full_subtract" => {
            let vals = [0, 1, msb, mask - 1, mask, rng.next_u64() & mask];
            let mut out = Vec::new();
            for c in [false, true] {
                for x in vals {
                    for y in vals {
                        out.push(pack_words(Some(c), width, &[x, y], in_bits));
                    }
                }
            }
            Some(out)
        }
        "ch" | "maj" | "xor_xor" | "median" => {
            let (a, b, c) = (1, 7 & mask, mask - 1);
            let mut triples = vec![
                (0, 0, 0),
                (mask, mask, mask),
                (a, b, c),
                (a, c, b),
                (b, a, c),
                (b, c, a),
                (c, a, b),
                (c, b, a),
                (a, a, c),
                (a, c, a),
                (c, a, a),
                (
                    0x5555_5555_5555_5555 & mask,
                    0xaaaa_aaaa_aaaa_aaaa & mask,
                    0x0f0f_0f0f_0f0f_0f0f & mask,
                ),
                (0, 0, mask),
                (mask, 0, 0),
                (0, mask, 0),
            ];
            for _ in 0..10 {
                triples.push((
                    rng.next_u64() & mask,
                    rng.next_u64() & mask,
                    rng.next_u64() & mask,
                ));
            }
            Some(
                triples
                    .into_iter()
                    .map(|(x, y, z)| pack_words(None, width, &[x, y, z], in_bits))
                    .collect(),
            )
        }
        "full_multiply" => {
            let mut quads = vec![
                (0, 0, 0, 0),
                (mask, mask, mask, mask),
                (mask, mask, 0, mask),
                (mask, mask, mask, 0),
                (mask, 1, mask, mask),
                (msb, 2, mask, 1),
                (0, mask, mask, 1),
                (mask, 0, 1, mask),
                (mask, 3, 2, 5 & mask),
            ];
            for _ in 0..12 {
                quads.push((
                    rng.next_u64() & mask,
                    rng.next_u64() & mask,
                    rng.next_u64() & mask,
                    rng.next_u64() & mask,
                ));
            }
            Some(
                quads
                    .into_iter()
                    .map(|(x, y, z, w)| pack_words(None, width, &[x, y, z, w], in_bits))
                    .collect(),
            )
        }
        "left_shift" | "right_shift" | "left_rotate" | "right_rotate" => {
            Some(shift_vectors(width, false, in_bits, rng))
        }
        "left_shift_with" | "right_shift_with" => Some(shift_vectors(width, true, in_bits, rng)),
        _ => None,
    }
}

fn shift_vectors(width: u32, with_fill: bool, in_bits: u32, rng: &mut Rng) -> Vec<Vec<u8>> {
    let count_bits = if width <= 16 { 4 } else { 8 };
    let max_count = (1_u64 << count_bits) - 1;
    let mask = width_mask(width);
    let counts = [
        0,
        1,
        2,
        (width / 2 - 1) as u64,
        (width / 2) as u64,
        (width - 1) as u64,
        width as u64,
        ((width + 1) as u64).min(max_count),
        max_count,
    ];
    let words = [
        0,
        1,
        1_u64 << (width - 1),
        mask,
        0x8045_176e_5293_b64d & mask,
        rng.next_u64() & mask,
    ];
    let fills: &[Option<bool>] = if with_fill {
        &[Some(false), Some(true)]
    } else {
        &[None]
    };

    let mut out = Vec::new();
    for &fill in fills {
        for &count in &counts {
            for &word in &words {
                let mut b = BitBuf::new();
                if let Some(f) = fill {
                    b.push_bit(f);
                }
                b.push_bits(count, count_bits);
                b.push_bits(word, width);
                out.push(b.into_bytes(in_bits));
            }
        }
    }
    out
}

fn window_vectors(in_bits: u32, rng: &mut Rng) -> Vec<Vec<u8>> {
    if in_bits <= 3 {
        return exhaustive_bits(in_bits);
    }

    let mut cases = Vec::new();
    let byte_len = in_bits.div_ceil(8) as usize;
    let push_pattern = |cases: &mut Vec<Vec<u8>>, f: &dyn Fn(u32) -> bool| {
        let mut b = BitBuf::new();
        for i in 0..in_bits {
            b.push_bit(f(i));
        }
        cases.push(b.into_bytes(in_bits));
    };

    push_pattern(&mut cases, &|_| false);
    push_pattern(&mut cases, &|_| true);
    push_pattern(&mut cases, &|i| i == 0);
    push_pattern(&mut cases, &|i| i == in_bits - 1);
    push_pattern(&mut cases, &|i| i == 0 || i == in_bits - 1);
    push_pattern(&mut cases, &|i| i % 2 == 0);
    push_pattern(&mut cases, &|i| i % 2 == 1);
    push_pattern(&mut cases, &|i| i == in_bits / 2);

    for _ in 0..4 {
        let mut b = BitBuf::new();
        let raw: Vec<u8> = (0..byte_len).map(|_| rng.next_u64() as u8).collect();
        for i in 0..in_bits {
            let bit = (raw[(i / 8) as usize] >> (7 - i % 8)) & 1 != 0;
            b.push_bit(bit);
        }
        cases.push(b.into_bytes(in_bits));
    }
    cases
}

fn div_mod_128_64_vectors(rng: &mut Rng) -> Vec<Vec<u8>> {
    let top = 1_u64 << 63;
    let max = u64::MAX;
    let mut cases = vec![
        // Exercise out-of-bounds divisors and overflowing quotients that return (u64::MAX, u64::MAX).
        (0, 0, 0),
        (0, max, top - 1),
        (top, 0, top),
        (top, max, top),
        (max, max, 0),
        (max, max, max),
        (max, 0, top),
        // Exercise normalized divisors including Burnikel-Ziegler overestimate triggers.
        (0, 0, top),
        (0, 1, top),
        (0, max, top),
        (1, 5, top),
        (top - 1, max, top),
        (top - 1, 0, top | 0xffff_ffff),
        (top - 1, 1, top | 0xffff_ffff),
        (0x7fff_ffff_8000_0000, 0, 0x8000_0000_ffff_ffff),
        (0x8000_0000_0000_0000, 0, 0x8000_0000_ffff_ffff),
        (0x8000_0000_ffff_fffe, 0, 0x8000_0000_ffff_ffff),
        (0x8000_0000_0000_0000, 0, 0x8000_0001_ffff_ffff),
        (max - 1, max, max),
        (max - 1, 0, max),
        (0x8000_0000_0000_0000, 0, 0x8000_0000_0000_0001),
        (0x8000_0000_0000_0000, max, 0x8000_0000_0000_0001),
    ];

    for d in [top, top + 1, 0xaaaa_aaaa_5555_5555, max] {
        for q in [1_u64, 2, top, max] {
            let prod = u128::from(q) * u128::from(d);
            cases.push(((prod >> 64) as u64, prod as u64, d));
        }
    }
    for _ in 0..8 {
        let d = rng.next_u64() | top;
        let ah = rng.next_u64() % d;
        cases.push((ah, rng.next_u64(), d));
    }

    cases
        .into_iter()
        .map(|(ah, al, d)| pack_words(None, 64, &[ah, al, d], 192))
        .collect()
}

fn parse_lock_vectors(rng: &mut Rng) -> Vec<Vec<u8>> {
    let mut vals = vec![
        0,
        1,
        499_999_998,
        499_999_999,
        500_000_000,
        500_000_001,
        0x7fff_ffff,
        0x8000_0000,
        u32::MAX,
    ];
    for _ in 0..6 {
        vals.push(rng.next_u32());
    }
    vals.into_iter()
        .map(|x| pack_words(None, 32, &[u64::from(x)], 32))
        .collect()
}

fn parse_sequence_vectors(rng: &mut Rng) -> Vec<Vec<u8>> {
    let mut vals = vec![
        0,
        1,
        0xffff,
        0x003f_abcd,
        0x003f_ffff,
        0x0040_0000,
        0x0040_0001,
        0x0040_ffff,
        0x7fff_ffff,
        0x8000_0000,
        0x8040_0001,
        0xffff_fffe,
        0xffff_ffff,
    ];
    for _ in 0..6 {
        vals.push(rng.next_u32());
    }
    vals.into_iter()
        .map(|x| pack_words(None, 32, &[u64::from(x)], 32))
        .collect()
}

fn eq_256_vectors(rng: &mut Rng) -> Vec<Vec<u8>> {
    let zero = [0_u8; 32];
    let ones = [0xff_u8; 32];
    let sample = rng.next_bytes::<32>();
    let mut out = vec![
        [zero, zero].concat(),
        [ones, ones].concat(),
        [sample, sample].concat(),
        [zero, ones].concat(),
    ];
    for bit in [0_usize, 1, 7, 31, 32, 127, 128, 254, 255] {
        let mut flipped = sample;
        flipped[bit / 8] ^= 1 << (7 - bit % 8);
        out.push([sample, flipped].concat());
    }
    out
}

fn sha_256_block_vectors(rng: &mut Rng) -> Vec<Vec<u8>> {
    let iv = sha256::state_to_bytes(sha256::IV);
    let mut abc = [0_u8; 64];
    abc[..4].copy_from_slice(b"abc\x80");
    abc[63] = 24;

    let mut out = vec![
        [iv.as_slice(), abc.as_slice()].concat(),
        vec![0_u8; 96],
        vec![0xff_u8; 96],
    ];
    let h1 = sha256::state_to_bytes(sha256::compress(sha256::IV, &abc));
    out.push([h1.as_slice(), rng.next_bytes::<64>().as_slice()].concat());
    for _ in 0..3 {
        out.push(
            [
                rng.next_bytes::<32>().as_slice(),
                rng.next_bytes::<64>().as_slice(),
            ]
            .concat(),
        );
    }
    out
}

fn ctx8_add_n_vectors(n: usize, in_bits: u32, rng: &mut Rng) -> Vec<Vec<u8>> {
    let iv = sha256::state_to_bytes(sha256::IV);
    let max_blocks = (1_u64 << 55) - 1;
    let payload: Vec<u8> = (0..n).map(|i| (i.wrapping_mul(37) ^ 0x5c) as u8).collect();
    let payload2: Vec<u8> = (0..n).map(|_| rng.next_u64() as u8).collect();
    let buf63: Vec<u8> = (0..63).map(|i| i as u8).collect();
    let buf33: Vec<u8> = (0..33).map(|i| (i * 3 + 1) as u8).collect();

    let mut out = Vec::new();
    let mut emit = |buf: &[u8], blocks: u64, h: [u8; 32], pad: u8, data: &[u8]| {
        let mut b = BitBuf::new();
        push_ctx8(&mut b, buf, blocks, h, pad);
        b.push_bytes(data);
        out.push(b.into_bytes(in_bits));
    };

    // Cover fresh state, dirty padding across block boundaries, and the exact 2^61 - 1 limit.
    emit(&[], 0, iv, 0x00, &payload);
    emit(&buf63, 1, iv, 0xa5, &payload2);
    emit(&buf33, 7, rng.next_bytes::<32>(), 0xff, &payload);
    if n < 64 {
        emit(&buf63[..63 - n], max_blocks, iv, 0x5a, &payload);
    } else {
        emit(&buf63, max_blocks - (n as u64 / 64), iv, 0x5a, &payload);
    }

    // Cover read overflow including 64-bit shift wrap and exact 2^61 overflow during append.
    emit(&[], 1_u64 << 55, iv, 0x00, &payload);
    emit(&[], 1_u64 << 58, iv, 0x00, &payload);
    emit(&buf63, u64::MAX, iv, 0xff, &payload);
    if n < 64 {
        emit(&buf63[..64 - n], max_blocks, iv, 0x00, &payload);
    } else {
        emit(&[], (1_u64 << 55) - (n as u64 / 64), iv, 0x00, &payload);
    }
    out
}

fn push_buffer511(b: &mut BitBuf, data: &[u8], pad: u8) {
    assert!(data.len() <= 511);
    let mut rem = data.len();
    let mut off = 0;
    for chunk in [256_usize, 128, 64, 32, 16, 8, 4, 2, 1] {
        if rem >= chunk {
            b.push_bit(true);
            b.push_bytes(&data[off..off + chunk]);
            off += chunk;
            rem -= chunk;
        } else {
            b.push_bit(false);
            for _ in 0..chunk {
                b.push_bytes(&[pad]);
            }
        }
    }
}

fn ctx8_add_buffer_511_vectors(rng: &mut Rng) -> Vec<Vec<u8>> {
    let iv = sha256::state_to_bytes(sha256::IV);
    let max_blocks = (1_u64 << 55) - 1;
    let buf63: Vec<u8> = (0..63).map(|i| (i * 5) as u8).collect();
    let full511: Vec<u8> = (0..511_usize)
        .map(|i| (i.wrapping_mul(29) ^ 0x33) as u8)
        .collect();
    let h_rand = rng.next_bytes::<32>();

    let mut out = Vec::new();
    let mut emit =
        |ctx_buf: &[u8], blocks: u64, h: [u8; 32], ctx_pad: u8, add: &[u8], buf_pad: u8| {
            let mut b = BitBuf::new();
            push_ctx8(&mut b, ctx_buf, blocks, h, ctx_pad);
            push_buffer511(&mut b, add, buf_pad);
            out.push(b.into_bytes(4927));
        };

    // Cover empty dirty buffers, multi-chunk merges, and the exact 2^61 - 1 boundary.
    emit(&[], 0, iv, 0xa5, &[], 0x5a);
    emit(&[], 0, iv, 0x00, &full511[..56], 0xff);
    emit(&buf63, 2, iv, 0xa5, &[0x42], 0x00);
    emit(&buf63, 0, iv, 0x00, &full511[..321], 0xa5);
    emit(&buf63[..17], 4, h_rand, 0xff, &full511, 0x00);
    emit(&[], (1_u64 << 55) - 8, iv, 0x00, &full511, 0x00);

    // Cover read overflow and exact 2^61 overflow during buffer append.
    emit(&[], 1_u64 << 55, iv, 0x00, &[], 0x00);
    emit(&[], u64::MAX, iv, 0x00, &[], 0x00);
    emit(&[0x01], (1_u64 << 55) - 8, iv, 0x00, &full511, 0x00);
    emit(&buf63, max_blocks, iv, 0x00, &[0x01], 0x00);
    out
}

fn ctx8_finalize_vectors(rng: &mut Rng) -> Vec<Vec<u8>> {
    let iv = sha256::state_to_bytes(sha256::IV);
    let max_blocks = (1_u64 << 55) - 1;
    let buf63: Vec<u8> = (0..63).map(|i| (i * 11 + 3) as u8).collect();

    let mut out = Vec::new();
    let mut emit = |buf: &[u8], blocks: u64, h: [u8; 32], pad: u8| {
        let mut b = BitBuf::new();
        push_ctx8(&mut b, buf, blocks, h, pad);
        out.push(b.into_bytes(830));
    };

    emit(&[], 0, iv, 0x00);
    emit(b"abc", 0, iv, 0xa5);
    emit(&buf63[..55], 0, iv, 0x00);
    emit(&buf63[..56], 0, iv, 0xff);
    emit(&buf63, 0, iv, 0x00);
    emit(&buf63[..19], 5, rng.next_bytes::<32>(), 0x5a);
    emit(&buf63, max_blocks, iv, 0xa5);

    // Cover read overflow at, above, and wrapping 2^55 blocks.
    emit(&[], 1_u64 << 55, iv, 0x00);
    emit(&buf63[..17], (1_u64 << 55) + 1, iv, 0x00);
    emit(&[], 1_u64 << 58, iv, 0x00);
    emit(&buf63, u64::MAX, iv, 0x00);
    out
}

pub fn core_vectors(id: u32, name: &str, in_bits: u32, rng: &mut Rng) -> Vec<Vec<u8>> {
    if is_legacy_scalar(name) {
        return legacy_scalar_vectors(in_bits);
    }

    match id {
        JET_DIV_MOD_128_64 => return div_mod_128_64_vectors(rng),
        JET_PARSE_LOCK => return parse_lock_vectors(rng),
        JET_PARSE_SEQUENCE => return parse_sequence_vectors(rng),
        JET_EQ_256 => return eq_256_vectors(rng),
        JET_SHA_256_IV | JET_SHA_256_CTX_8_INIT | JET_TAPDATA_INIT => return vec![Vec::new()],
        JET_SHA_256_BLOCK => return sha_256_block_vectors(rng),
        JET_SHA_256_CTX_8_ADD_1..=JET_SHA_256_CTX_8_ADD_512 => {
            let n = 1_usize << (id - JET_SHA_256_CTX_8_ADD_1);
            return ctx8_add_n_vectors(n, in_bits, rng);
        }
        JET_SHA_256_CTX_8_ADD_BUFFER_511 => return ctx8_add_buffer_511_vectors(rng),
        JET_SHA_256_CTX_8_FINALIZE => return ctx8_finalize_vectors(rng),
        JET_FULL_LEFT_SHIFT_8_1..=JET_RIGHT_EXTEND_32_64 => {
            return window_vectors(in_bits, rng);
        }
        _ => {}
    }

    if let Some(v) = word_vectors(name, in_bits, rng) {
        return v;
    }
    if let Some(v) = secp_cases::secp_vectors(id, rng) {
        return v;
    }

    panic!("unhandled Core jet {id} ({name})");
}
