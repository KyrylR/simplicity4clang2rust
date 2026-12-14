//! Deterministic execution vectors for all 44 secp256k1 Core jets.
use simplicity_core::jets::core::*;
use simplicity_core::sha256;

use crate::{BitBuf, Rng, unhex32};

pub const FIELD_P: &str = "fffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffc2f";
pub const GROUP_N: &str = "fffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141";
pub const GX: &str = "79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798";
pub const G2X: &str = "c6047f9441ed7d6d3045406e95c07cd85c778e4b8cef3ca7abac09b95c709ee5";
pub const G3X: &str = "f9308a019258c31049344f85f89d5229b531c845836f99b08601f113bce036f9";

const BETA: &str = "7ae96a2b657c07106e64479eac3434e99cf0497512f58995c1396c28719501ee";
const LAMBDA: &str = "5363ad4cc05c30e0a5261c028812645a122e22ea20816678df02967c1b23bd72";
const GY: &str = "483ada7726a3c4655da4fbfc0e1108a8fd17b448a68554199c47d08ffb10d4b8";
const NEG_GY: &str = "b7c52588d95c3b9aa25b0403f1eef75702e84bb7597aabe663b82f6f04ef2777";
const G2Y: &str = "1ae168fea63dc339a3c58419466ceaeef7f632653266d0e1236431a950cfe52a";
const G3Y: &str = "388f7b0f632de8140fe337e62a37f3566500a99934c2231b6cb9fd7584b8e672";
const G_SCALE2_X: &str = "e6f999fbe772eeb156818a573a1c2c1c0a6ff36cb738a36567ca056d5be06231";
const G_SCALE2_Y: &str = "41d6d3b9351e232aed27dfe070884547e8bda245342aa0cce23e8481d886ad62";
const BETA_GX: &str = "bcace2e99da01887ab0102b696902325872844067f15e98da7bba04400b88fcb";
const X1_Y: &str = "4218f20ae6c646b363db68605822fb14264ca8d2587fdd6fbc750d587e76a7ee";

fn small32(v: u8) -> [u8; 32] {
    let mut out = [0_u8; 32];
    out[31] = v;
    out
}

fn add_small32(mut x: [u8; 32], delta: i8) -> [u8; 32] {
    x[31] = x[31].checked_add_signed(delta).unwrap();
    x
}

fn be_sub_borrow(a: [u8; 32], b: [u8; 32]) -> ([u8; 32], bool) {
    let mut out = [0_u8; 32];
    let mut borrow = 0_i16;
    for i in (0..32).rev() {
        let diff = i16::from(a[i]) - i16::from(b[i]) - borrow;
        if diff < 0 {
            out[i] = (diff + 256) as u8;
            borrow = 1;
        } else {
            out[i] = diff as u8;
            borrow = 0;
        }
    }
    (out, borrow != 0)
}

fn be_sub(a: [u8; 32], b: [u8; 32]) -> Option<[u8; 32]> {
    let (out, borrowed) = be_sub_borrow(a, b);
    (!borrowed).then_some(out)
}

fn be_add_mod_n(a: [u8; 32], b: [u8; 32]) -> [u8; 32] {
    let n = unhex32(GROUP_N);
    let a = be_sub(a, n).unwrap_or(a);
    let b = be_sub(b, n).unwrap_or(b);
    let mut sum = [0_u8; 32];
    let mut carry = 0_u16;
    for i in (0..32).rev() {
        let v = u16::from(a[i]) + u16::from(b[i]) + carry;
        sum[i] = v as u8;
        carry = v >> 8;
    }
    let (reduced, borrowed) = be_sub_borrow(sum, n);
    if carry != 0 || !borrowed {
        reduced
    } else {
        sum
    }
}

fn tagged_hash(tag: &[u8], parts: &[&[u8]]) -> [u8; 32] {
    let digest = sha256::hash_bytes(tag);
    let mut preimage = Vec::new();
    preimage.extend_from_slice(&digest);
    preimage.extend_from_slice(&digest);
    for p in parts {
        preimage.extend_from_slice(p);
    }
    sha256::hash_bytes(&preimage)
}

fn bip340_challenge(r: &[u8; 32], pk: &[u8; 32], msg: &[u8; 32]) -> [u8; 32] {
    tagged_hash(b"BIP0340/challenge", &[r, pk, msg])
}

fn simplicity_sig_msg_hash(msg: &[u8; 64]) -> [u8; 32] {
    tagged_hash(b"Simplicity\x1fSignature", &[msg])
}

fn join(parts: &[&[u8]]) -> Vec<u8> {
    let mut out = Vec::new();
    for p in parts {
        out.extend_from_slice(p);
    }
    out
}

fn compressed_point(odd: bool, x: [u8; 32]) -> BitBuf {
    let mut b = BitBuf::new();
    b.push_bit(odd);
    b.push_bytes(&x);
    b
}

fn field_edges(rng: &mut Rng) -> Vec<[u8; 32]> {
    let p = unhex32(FIELD_P);
    vec![
        small32(0),
        small32(1),
        small32(2),
        small32(3),
        small32(4),
        small32(7),
        small32(9),
        add_small32(p, -2),
        add_small32(p, -1),
        p,
        add_small32(p, 1),
        add_small32(p, 3),
        add_small32(p, 4),
        [0xff; 32],
        unhex32(BETA),
        unhex32(GX),
        unhex32(GY),
        rng.next_bytes::<32>(),
    ]
}

fn scalar_edges(rng: &mut Rng) -> Vec<[u8; 32]> {
    let n = unhex32(GROUP_N);
    let mut half_n = n;
    for i in (1..32).rev() {
        half_n[i] = (half_n[i] >> 1) | (half_n[i - 1] << 7);
    }
    half_n[0] >>= 1;
    vec![
        small32(0),
        small32(1),
        small32(2),
        add_small32(n, -2),
        add_small32(n, -1),
        n,
        add_small32(n, 1),
        unhex32(FIELD_P),
        [0xff; 32],
        unhex32(LAMBDA),
        half_n,
        rng.next_bytes::<32>(),
    ]
}

fn arith_vectors(id: u32, rng: &mut Rng) -> Option<Vec<Vec<u8>>> {
    let p = unhex32(FIELD_P);
    let n = unhex32(GROUP_N);
    match id {
        JET_FE_NORMALIZE | JET_FE_NEGATE | JET_FE_SQUARE | JET_FE_MULTIPLY_BETA | JET_FE_INVERT
        | JET_FE_SQUARE_ROOT | JET_FE_IS_ZERO | JET_FE_IS_ODD => {
            Some(field_edges(rng).into_iter().map(|x| x.to_vec()).collect())
        }
        JET_FE_ADD | JET_FE_MULTIPLY => Some(
            [
                (small32(0), small32(0)),
                (small32(0), small32(1)),
                (p, small32(0)),
                (p, p),
                (add_small32(p, -1), small32(1)),
                (add_small32(p, -1), small32(2)),
                (add_small32(p, -1), add_small32(p, -1)),
                ([0xff; 32], [0xff; 32]),
                (unhex32(BETA), unhex32(BETA)),
                (unhex32(GX), unhex32(GY)),
                (small32(2), add_small32(p, -1)),
                (rng.next_bytes::<32>(), rng.next_bytes::<32>()),
            ]
            .into_iter()
            .map(|(a, b)| [a, b].concat())
            .collect(),
        ),
        JET_SCALAR_NORMALIZE
        | JET_SCALAR_NEGATE
        | JET_SCALAR_SQUARE
        | JET_SCALAR_MULTIPLY_LAMBDA
        | JET_SCALAR_INVERT
        | JET_SCALAR_IS_ZERO => Some(scalar_edges(rng).into_iter().map(|x| x.to_vec()).collect()),
        JET_SCALAR_ADD | JET_SCALAR_MULTIPLY => Some(
            [
                (small32(0), small32(0)),
                (small32(0), small32(1)),
                (n, small32(0)),
                (n, n),
                (add_small32(n, -1), small32(1)),
                (add_small32(n, -1), small32(2)),
                (add_small32(n, -1), add_small32(n, -1)),
                ([0xff; 32], [0xff; 32]),
                (unhex32(LAMBDA), unhex32(LAMBDA)),
                (small32(2), add_small32(n, -1)),
                (rng.next_bytes::<32>(), rng.next_bytes::<32>()),
            ]
            .into_iter()
            .map(|(a, b)| [a, b].concat())
            .collect(),
        ),
        _ => None,
    }
}

fn curve_vectors(id: u32, rng: &mut Rng) -> Option<Vec<Vec<u8>>> {
    let p = unhex32(FIELD_P);
    let n = unhex32(GROUP_N);
    let (zero, one, two, three, max) = (small32(0), small32(1), small32(2), small32(3), [0xff; 32]);
    let (gx, gy, neg_gy) = (unhex32(GX), unhex32(GY), unhex32(NEG_GY));
    let (g2x, g2y, g3x, g3y) = (unhex32(G2X), unhex32(G2Y), unhex32(G3X), unhex32(G3Y));

    let g = join(&[&gx, &gy]);
    let neg_g = join(&[&gx, &neg_gy]);
    let g2 = join(&[&g2x, &g2y]);
    let g3 = join(&[&g3x, &g3y]);
    let beta_g = join(&[&unhex32(BETA_GX), &gy]);
    let x1_ge_noncanon = join(&[&add_small32(p, 1), &unhex32(X1_Y)]);
    let x1_gej_noncanon = join(&[&add_small32(p, 1), &unhex32(X1_Y), &add_small32(p, 1)]);
    let twist_ge = join(&[&two, &zero]);
    let off_ge = join(&[&one, &one]);

    let gj = join(&[&gx, &gy, &one]);
    let neg_gj = join(&[&gx, &neg_gy, &one]);
    let g2j = join(&[&g2x, &g2y, &one]);
    let g_rescaled = join(&[&unhex32(G_SCALE2_X), &unhex32(G_SCALE2_Y), &two]);
    let g_noncanon = join(&[&gx, &gy, &add_small32(p, 1)]);
    let inf = join(&[&zero, &zero, &zero]);
    let inf_on_curve = join(&[&one, &one, &zero]);
    let inf_bad = join(&[&two, &three, &zero]);
    let inf_p = join(&[&zero, &zero, &p]);
    let twist = join(&[&two, &zero, &one]);
    let off = join(&[&zero, &zero, &one]);

    let mut msb = [0_u8; 32];
    msb[0] = 0x80;
    let mut pow127 = [0_u8; 32];
    pow127[16] = 0x80;
    let mut pow128 = [0_u8; 32];
    pow128[15] = 1;
    let mut pow128_m1 = [0_u8; 32];
    pow128_m1[16..].fill(0xff);
    let mut pow128_p1 = pow128;
    pow128_p1[31] = 1;
    let lambda = unhex32(LAMBDA);
    let neg_lambda = be_sub(n, lambda).unwrap();

    match id {
        JET_GEJ_INFINITY => Some(vec![Vec::new()]),
        JET_GEJ_RESCALE => Some(vec![
            join(&[&gj, &zero]),
            join(&[&gj, &one]),
            join(&[&gj, &two]),
            join(&[&gj, &p]),
            join(&[&gj, &add_small32(p, 1)]),
            join(&[&inf, &two]),
            join(&[&inf_bad, &three]),
            join(&[&twist, &small32(7)]),
            join(&[&g_rescaled, &max]),
        ]),
        JET_GEJ_NORMALIZE => Some(vec![
            gj,
            g_rescaled,
            g_noncanon,
            inf,
            inf_on_curve,
            inf_bad,
            inf_p,
            twist,
        ]),
        JET_GEJ_NEGATE => Some(vec![
            gj,
            g_rescaled,
            inf,
            inf_bad,
            twist,
            join(&[&gx, &p, &one]),
        ]),
        JET_GE_NEGATE => Some(vec![
            g,
            neg_g,
            g2,
            twist_ge,
            join(&[&zero, &p]),
            join(&[&max, &max]),
        ]),
        JET_GEJ_DOUBLE => Some(vec![gj, g_rescaled, inf, inf_on_curve, inf_bad, twist, off]),
        JET_GEJ_ADD => Some(vec![
            join(&[&inf, &inf_bad]),
            join(&[&inf_bad, &inf]),
            join(&[&gj, &inf]),
            join(&[&inf, &gj]),
            join(&[&gj, &g_rescaled]),
            join(&[&gj, &neg_gj]),
            join(&[&gj, &g2j]),
            join(&[&twist, &gj]),
            join(&[&twist, &twist]),
        ]),
        JET_GEJ_GE_ADD | JET_GEJ_GE_ADD_EX => Some(vec![
            join(&[&inf_bad, &g]),
            join(&[&inf, &g]),
            join(&[&gj, &g]),
            join(&[&g_rescaled, &g]),
            join(&[&gj, &neg_g]),
            join(&[&g_rescaled, &neg_g]),
            join(&[&twist, &twist_ge]),
            join(&[&twist, &g]),
            join(&[&g_rescaled, &g2]),
        ]),
        JET_GEJ_IS_INFINITY => Some(vec![inf, inf_on_curve, inf_bad, inf_p, gj, twist]),
        JET_GEJ_EQUIV => Some(vec![
            join(&[&inf, &inf_bad]),
            join(&[&inf, &gj]),
            join(&[&gj, &g_rescaled]),
            join(&[&gj, &g_noncanon]),
            join(&[&gj, &neg_gj]),
            join(&[&gj, &g2j]),
            join(&[&twist, &join(&[&two, &small32(4), &one])]),
        ]),
        JET_GEJ_GE_EQUIV => Some(vec![
            join(&[&inf, &g]),
            join(&[&gj, &g]),
            join(&[&g_rescaled, &g]),
            join(&[&gj, &neg_g]),
            join(&[&gj, &g2]),
            join(&[&twist, &join(&[&two, &small32(4)])]),
            join(&[&twist, &twist_ge]),
        ]),
        JET_GEJ_X_EQUIV => Some(vec![
            join(&[&gx, &gj]),
            join(&[&gx, &g_rescaled]),
            join(&[&gx, &inf]),
            join(&[&zero, &inf]),
            join(&[&gx, &inf_bad]),
            join(&[&g2x, &g_rescaled]),
            join(&[&p, &join(&[&zero, &one, &one])]),
        ]),
        JET_GEJ_Y_IS_ODD => Some(vec![
            gj,
            neg_gj,
            g_rescaled,
            join(&[
                &unhex32(G_SCALE2_X),
                &be_sub(p, unhex32(G_SCALE2_Y)).unwrap(),
                &two,
            ]),
            inf,
            inf_bad,
            twist,
        ]),
        JET_GEJ_IS_ON_CURVE => Some(vec![
            gj,
            g_rescaled,
            x1_gej_noncanon,
            inf,
            inf_on_curve,
            inf_bad,
            twist,
            off,
        ]),
        JET_GE_IS_ON_CURVE => Some(vec![
            g,
            neg_g,
            g2,
            g3,
            x1_ge_noncanon,
            twist_ge,
            off_ge,
            join(&[&zero, &zero]),
        ]),
        JET_DECOMPRESS => Some(
            [
                (false, gx),
                (true, gx),
                (false, g2x),
                (true, g2x),
                (false, add_small32(p, 1)),
                (true, add_small32(p, 1)),
                (false, zero),
                (true, zero),
                (false, small32(5)),
                (false, p),
                (true, max),
            ]
            .into_iter()
            .map(|(odd, x)| compressed_point(odd, x).into_bytes(257))
            .collect(),
        ),
        JET_GENERATE => Some(
            [
                zero,
                one,
                two,
                three,
                add_small32(n, -2),
                add_small32(n, -1),
                n,
                add_small32(n, 1),
                pow127,
                pow128_m1,
                pow128,
                pow128_p1,
                msb,
                max,
                lambda,
                neg_lambda,
            ]
            .into_iter()
            .map(|s| s.to_vec())
            .collect(),
        ),
        JET_SCALE => Some(vec![
            // Exercise on-curve inputs across canonical, non-canonical, and GLV boundary scalars.
            join(&[&zero, &gj]),
            join(&[&one, &gj]),
            join(&[&two, &g_rescaled]),
            join(&[&add_small32(n, -1), &gj]),
            join(&[&n, &gj]),
            join(&[&pow128, &g_rescaled]),
            join(&[&msb, &g_rescaled]),
            join(&[&three, &inf]),
            join(&[&small32(5), &inf_on_curve]),
            join(&[&lambda, &gj]),
            join(&[&neg_lambda, &neg_gj]),
            join(&[&two, &x1_gej_noncanon]),
            // Exercise off-curve rejections including invalid infinity and twist points.
            join(&[&zero, &off]),
            join(&[&one, &off]),
            join(&[&one, &twist]),
            join(&[&zero, &inf_bad]),
            join(&[&one, &inf_bad]),
        ]),
        JET_LINEAR_COMBINATION_1 => Some(vec![
            // Exercise on-curve combinations including cancellation and infinity.
            join(&[&zero, &gj, &zero]),
            join(&[&one, &gj, &one]),
            join(&[&one, &g_rescaled, &add_small32(n, -1)]),
            join(&[&msb, &g_rescaled, &max]),
            join(&[&two, &inf, &three]),
            join(&[&small32(7), &inf_on_curve, &one]),
            join(&[&n, &gj, &two]),
            // Exercise off-curve rejections.
            join(&[&zero, &off, &one]),
            join(&[&one, &inf_bad, &zero]),
            join(&[&two, &twist, &three]),
        ]),
        JET_LINEAR_VERIFY_1 => Some(vec![
            // Exercise valid equations including unnormalized scalars and endomorphism points.
            join(&[&one, &g, &one, &g2]),
            join(&[&one, &g, &two, &g3]),
            join(&[&two, &g, &one, &g3]),
            join(&[&zero, &g, &one, &g]),
            join(&[&one, &g, &zero, &g]),
            join(&[&add_small32(n, -1), &g, &two, &g]),
            join(&[&add_small32(n, 1), &g, &add_small32(n, 1), &g2]),
            join(&[&lambda, &g, &zero, &beta_g]),
            // Exercise mismatched sums, cancellation to infinity, and off-curve operands.
            join(&[&one, &g, &one, &g]),
            join(&[&one, &g, &add_small32(n, -1), &g]),
            join(&[&zero, &off_ge, &one, &g]),
            join(&[&zero, &g, &one, &off_ge]),
            join(&[&one, &twist_ge, &zero, &twist_ge]),
        ]),
        JET_POINT_VERIFY_1 => {
            let pv = |ka: [u8; 32],
                      a_odd: bool,
                      ax: [u8; 32],
                      kg: [u8; 32],
                      b_odd: bool,
                      bx: [u8; 32]| {
                let mut b = BitBuf::new();
                b.push_bytes(&ka);
                b.push_buf(&compressed_point(a_odd, ax));
                b.push_bytes(&kg);
                b.push_buf(&compressed_point(b_odd, bx));
                b.into_bytes(1026)
            };
            Some(vec![
                // Exercise valid compressed-point equations.
                pv(one, false, gx, one, false, g2x),
                pv(one, false, gx, two, false, g3x),
                pv(add_small32(n, -1), false, gx, zero, true, gx),
                pv(zero, false, g2x, one, false, gx),
                pv(add_small32(n, 1), false, gx, add_small32(n, 1), false, g2x),
                // Exercise parity mismatches, invalid x-coordinates, and cancellation.
                pv(one, false, gx, one, true, g2x),
                pv(one, false, gx, one, false, gx),
                pv(one, false, zero, one, false, gx),
                pv(one, false, gx, one, false, zero),
                pv(one, false, gx, add_small32(n, -1), false, gx),
            ])
        }
        JET_SWU => {
            let mut vals: Vec<Vec<u8>> = (0..=12_u8).map(|v| small32(v).to_vec()).collect();
            vals.extend([
                add_small32(p, -1).to_vec(),
                p.to_vec(),
                add_small32(p, 1).to_vec(),
                max.to_vec(),
                rng.next_bytes::<32>().to_vec(),
            ]);
            Some(vals)
        }
        JET_HASH_TO_CURVE => Some(vec![
            zero.to_vec(),
            one.to_vec(),
            max.to_vec(),
            p.to_vec(),
            n.to_vec(),
            rng.next_bytes::<32>().to_vec(),
            rng.next_bytes::<32>().to_vec(),
        ]),
        JET_BIP_0340_VERIFY => {
            // Include official BIP-340 vector 0 plus constructed valid and invalid Schnorr proofs.
            let v0_pk = g3x;
            let v0_r = unhex32("e907831f80848d1069a5371b402410364bdf1c5f8307b0084c55f1ce2dca8215");
            let v0_s = unhex32("25f66a4a85ea8b71e482a74f382d2ce5ebeee8fdb2172f477df4900d310536c0");
            let msg_a = [0x42_u8; 32];
            let msg_b = [0xff_u8; 32];
            let e_a = bip340_challenge(&gx, &gx, &msg_a);
            let s_a = be_add_mod_n(one, e_a);
            let s_a_odd_r = be_add_mod_n(add_small32(n, -1), e_a);
            let s_b = be_add_mod_n(one, bip340_challenge(&gx, &gx, &msg_b));
            let mut bad_msg = zero;
            bad_msg[31] = 1;

            Some(vec![
                join(&[&v0_pk, &zero, &v0_r, &v0_s]),
                join(&[&gx, &msg_a, &gx, &s_a]),
                join(&[&gx, &msg_b, &gx, &s_b]),
                join(&[&v0_pk, &bad_msg, &v0_r, &v0_s]),
                join(&[&gx, &msg_a, &gx, &s_a_odd_r]),
                join(&[&gx, &msg_a, &gx, &e_a]),
                join(&[&p, &zero, &v0_r, &v0_s]),
                join(&[&v0_pk, &zero, &p, &v0_s]),
                join(&[&v0_pk, &zero, &v0_r, &n]),
                join(&[&zero, &zero, &v0_r, &v0_s]),
            ])
        }
        JET_CHECK_SIG_VERIFY => {
            let msg0 = [0_u8; 64];
            let msg1 = [0x37_u8; 64];
            let msg2 = [0xff_u8; 64];
            let mut bad_msg1 = msg1;
            bad_msg1[63] ^= 1;

            let s0_valid =
                unhex32("2abd02f7dd82b0c9fa448d74233db010ca8aa46edce75a4e6e1f31be19854040");
            let s0_odd_r =
                unhex32("1bdf8742f1f105e5e55bc2f477f30ecc932c535cc4afc3620ea8fca3e93486fc");
            let s1 = be_add_mod_n(
                one,
                bip340_challenge(&gx, &gx, &simplicity_sig_msg_hash(&msg1)),
            );
            let s2 = be_add_mod_n(
                one,
                bip340_challenge(&gx, &gx, &simplicity_sig_msg_hash(&msg2)),
            );

            Some(vec![
                join(&[&gx, &msg0, &gx, &s0_valid]),
                join(&[&gx, &msg1, &gx, &s1]),
                join(&[&gx, &msg2, &gx, &s2]),
                join(&[&gx, &msg0, &gx, &s0_odd_r]),
                join(&[&gx, &bad_msg1, &gx, &s1]),
                join(&[&p, &msg0, &gx, &s0_valid]),
                join(&[&gx, &msg0, &p, &s0_valid]),
                join(&[&gx, &msg0, &gx, &n]),
                join(&[&zero, &msg0, &gx, &s0_valid]),
            ])
        }
        _ => None,
    }
}

pub fn secp_vectors(id: u32, rng: &mut Rng) -> Option<Vec<Vec<u8>>> {
    arith_vectors(id, rng).or_else(|| curve_vectors(id, rng))
}
