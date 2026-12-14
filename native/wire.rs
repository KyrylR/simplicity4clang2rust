use simplicity_core::codec::{BitReader, BitWriter, CodecError, decode_natural, encode_natural};

#[repr(C)]
#[derive(Clone, Copy)]
struct Stream {
    arr: *const u8,
    len: usize,
    offset: u8,
}

unsafe extern "C" {
    fn simplicity_readNBits(n: i32, s: *mut Stream) -> i32;
    fn simplicity_decodeUptoMaxInt(s: *mut Stream) -> i32;
    fn simplicity_closeBitstream(s: *mut Stream) -> i32;
}

// Pinned C/include/simplicity/errorCodes.h
fn result(v: i32) -> Result<u32, CodecError> {
    match v {
        -2 => Err(CodecError::Range),
        -12 => Err(CodecError::Eof),
        -14 => Err(CodecError::TrailingBytes),
        -16 => Err(CodecError::Padding),
        n => Ok(n.try_into().unwrap()),
    }
}

fn check(bytes: &[u8], pos: usize, counts: &mut [usize; 5]) {
    let data = &bytes[pos / 8..];
    let start = Stream {
        arr: data.as_ptr(),
        len: data.len(),
        offset: (pos % 8) as u8,
    };
    let mut close = start;
    let end = unsafe { simplicity_closeBitstream(&mut close) };
    assert_eq!(
        result(end).map(|_| ()),
        BitReader::new(pos as u64).close(bytes)
    );
    counts[0] += 1;
    for op in 0..=32 {
        let mut c = start;
        let mut r = BitReader::new(pos as u64);
        // The last operation decodes a positive integer. All earlier operations are widths.
        let (got, expected, i) = if op == 32 {
            (
                unsafe { simplicity_decodeUptoMaxInt(&mut c) },
                decode_natural(&mut r, bytes),
                3,
            )
        } else {
            (
                unsafe { simplicity_readNBits(op, &mut c) },
                r.read(bytes, op as u32),
                1,
            )
        };
        assert_eq!(result(got), expected, "data={bytes:?}, pos={pos}, op={op}");
        counts[i + usize::from(got < 0)] += 1;
        if got >= 0 {
            assert_eq!(
                (bytes.len() - c.len) * 8 + c.offset as usize,
                r.pos as usize
            );
            assert_eq!(c.arr, bytes[r.pos as usize / 8..].as_ptr());
        }
    }
}

fn main() {
    let mut counts = [0; 5];
    check(&[], 0, &mut counts);
    for v in 0..=u8::MAX {
        for p in 0..=8 {
            check(&[v], p, &mut counts);
        }
    }
    for v in 0..=u16::MAX {
        for p in 0..=16 {
            check(&v.to_be_bytes(), p, &mut counts);
        }
    }
    for k in 0..31 {
        for n in [1u32 << k, (2u32 << k) - 1] {
            for p in 0..8 {
                let mut buf = [0xa5; 8];
                let mut w = BitWriter::new(p);
                encode_natural(&mut w, &mut buf, n).unwrap();
                for len in 1..=buf.len() {
                    check(&buf[..len], p as usize, &mut counts);
                }
            }
        }
    }
    println!("All native checks passed, including error category and successful read cursors.");
    println!(
        "close={} read_success={} read_error={} natural_success={} natural_error={}",
        counts[0], counts[1], counts[2], counts[3], counts[4]
    );
}
