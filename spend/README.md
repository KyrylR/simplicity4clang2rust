# Signed Elements spends

`compare.rs` creates one single-leaf Taproot output for a key and one for a
key with a height lock. It checks both control blocks with the Elements library
using Simplicity leaf version `0xbe`.
One synthetic input spends 100,000 explicit units into a payment and a fee.
Two public test scalars supply deterministic BIP340 signatures in process.
The stack holds the signature, program, CMR, control block and optional annex.

Rust decodes the disclosure and calls `ElementsEnv::verify_spend`.
`reference.c` reads a header (genesis, Rust txid and AMR), the serialized spent
output and the serialized transaction. It extracts this fixture's fields and
calls `simplicity_elements_execSimplicity`. Both use input 0, minimum 0 and a
budget of 50 plus the serialized stack size in WU. C checks the AMR, and the
driver checks the returned identity hash on success. It also compares the
signing digest on every case using C's internal `txEnv.sigAllHash` and Rust's
`try_sighash_all`. Only success and a failed jet are expected.

**22 matched cases agree, with 9 accepts and 13 rejects.**

| What changes | Accepted | Rejected |
| --- | ---: | ---: |
| Original key spend, signature bit, signer and fee | 2 | 3 |
| Committed payment, new issuance and reissuance, each with stale and fresh signatures | 3 | 3 |
| Height lock at 100, each transaction independently signed | 2 | 3 |
| Two annexes and three signing inputs per annex | 2 | 4 |

Moving one unit from payment to fee invalidates the signature. Signing the
changed transaction restores acceptance. The commitment and issuance cases
also change the digest. They exercise serialization and signature checks
without validating balance, range proofs, token ownership or issuance rules.

The height policy accepts lock heights 100 and 101. Height 99, a timestamp
lock and a final input sequence all fail. These are script conditions on the
transaction, independent of the current chain height.

## Annex boundary

For stacks of at least two items, Rust checks only the final item for a
leading `0x50` and strips one marker. Its separate constructor argument is
visible via `annex()` but supplying that argument alone leaves the digest
unchanged. C hashes exactly the supplied buffer. To match Rust for both
`50` and `50 11 22` (hex), pass the payload to C, including a present
zero-length buffer for `50`.

| Signature covers | Rust and C with payload | C including marker |
| --- | --- | --- |
| Original spend without annex | Reject | Reject |
| Payload | Accept | Reject |
| Marker and payload | Reject | Accept |

The harness requires these results for both annexes. The six extra C runs
differ in digest from Rust and four differ in decision. A second marker in
the Rust signing fixture gives the digest for C retaining one. This isolates
a caller representation mismatch.

In [Elements at 3c40bb9](https://github.com/ElementsProject/elements/blob/3c40bb994720616841715448cb9957ada984c556/src/script/interpreter.cpp#L2594-L2601),
the Simplicity adapter advances the data pointer by one byte and subtracts one
from the length for [the annex tag](https://github.com/ElementsProject/elements/blob/3c40bb994720616841715448cb9957ada984c556/src/script/script.h#L59-L62).
This matches [Rust's input view](https://github.com/KyrylR/rust4simplicity/blob/ee9a7c358ac748661443b80e1655991d15ac8760/rust/crates/simplicity/src/jet/elements/mod.rs#L280-L287).
[Raw C](https://github.com/BlockstreamResearch/simplicity/blob/4e0beb5947b7e75ee7974d82a1447e89a0b4b5d6/C/elements/env.c#L69-L76)
uses the buffer it receives. The Elements comparison is source inspection
at that revision. The runner executes the two libraries directly.

These are finite native checks. They trust the generated fixture, Elements
serialization and Taproot library, signer, and the small C reader. The reader
supports only these transaction shapes and one-byte CompactSizes. No real UTXO,
chain state, node validation, or general transaction parity proof is involved.

## Run just this comparison

From the connector root in Bash, set `C` to the absolute pinned C source
directory and `libs` to the pinned Rust 1.88.0 debug build directory used by
`scripts/run-native.sh`. Both revisions are in `upstream.lock`.

```bash
set -e
root=$PWD
out="$root/contexts/evidence/spend"
mkdir -p "$out"
(
  cd "$C"
  clang -std=c11 -O2 -DNO_SHA_NI_FLAG -I. -Iinclude "$root/spend/reference.c" \
    dag.c eval.c bitstream.c cmr.c deserialize.c frame.c jets.c jets-secp256k1.c \
    rsort.c sha256.c type.c typeInference.c elements/{env,exec,ops,elementsJets,primitive,cmr,txEnv}.c \
    -o "$out/c-signed"
)
rustc +1.88.0 --edition 2024 -Dwarnings spend/compare.rs -L dependency="$libs/deps" \
  --extern simplicity="$libs/libsimplicity.rlib" -o "$out/rust-signed"
"$out/rust-signed" "$out/c-signed"
```
