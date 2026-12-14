//! Hash a compact product of bits with the extracted Rust entry point.
use std::io::{self, Read, Write};

use simplicity_core::codec::{BitReader, BitWriter, hash_compact_value_and_materialize};
use simplicity_core::types::{ty_prod_entry, ty_sum_entry, ty_unit_entry};

fn main() {
    // Type i is a product of i bits, starting with the unit and a sum of two units.
    let mut tys = vec![ty_unit_entry()];
    tys.push(ty_sum_entry(&tys, 1, 0, 0).unwrap());
    let mut input = Vec::new();
    io::stdin().read_to_end(&mut input).unwrap();
    let mut output = io::BufWriter::new(io::stdout().lock());
    let mut stack = Vec::new();
    let mut input = input.as_slice();

    // Each record is a big-endian offset and length, followed by exactly the bytes it spans.
    while !input.is_empty() {
        let offset = u16::from_be_bytes(input[..2].try_into().unwrap());
        let len = u16::from_be_bytes(input[2..4].try_into().unwrap());
        let end = u64::from(offset) + u64::from(len);
        let (bytes, rest) = input[4..].split_at(end.div_ceil(8) as usize);
        while tys.len() <= usize::from(len) {
            let i = tys.len();
            tys.push(ty_prod_entry(&tys, i, 1, (i - 1) as u32).unwrap());
        }
        stack.resize(tys.len(), 0);
        let mut reader = BitReader::new(offset.into());
        let digest = hash_compact_value_and_materialize(
            &mut reader,
            bytes,
            &tys,
            len.into(),
            &mut stack,
            &mut BitWriter::new(0),
            &mut vec![0; bytes.len()],
        )
        .unwrap();
        assert_eq!(reader.pos, end);
        output.write_all(&digest).unwrap();
        input = rest;
    }
}
