# What the native programs did

Run `./check native` with the [default inputs](../fixtures/README.md) to reproduce these counts. They are grouped by observation. Multiple tests can exercise the same program. CI retains a log for each job and a per-jet JSON report from the connector.

## From bytes to a decision

[The C driver](../admission/reference.c) and [the Rust driver](../admission/spend.rs) decode the same disclosures. For 777 cases, [the comparison](../admission/compare.py) matched 4,446 live rows in order. Each row includes the two type widths and type roots, commitment root (CMR), identity hash root (IHR) and annotated Merkle root (AMR). C hidden rows have no separate live Rust row. Their commitments contribute to the parent.

The drivers also match cells, machine words, frames and milliweight. The internal comparison passes C's word width into Rust, 16 bits on the tested host. The public Rust spend path uses its own host width. Word counts with different widths are not expected to coincide.

Each disclosure gets six calls to the public spend APIs. The driver tests a sufficient budget, one unit less, a minimum equal to the rounded price, two extreme-budget cases, and a wrong script CMR with zero budget. The harness compares the following [normalized results](../admission/spend.rs), without requiring the two APIs to expose identical error types.

| Outcome | Matching calls |
| --- | ---: |
| Accepted | 1,520 |
| Above maximum budget | 780 |
| At or below minimum | 1,550 |
| Script CMR mismatch | 777 |
| Insufficient coverage | 6 |
| Pruned branch reached | 8 |
| Excess memory | 5 |
| Jet failed | 16 |
| **Total** | **4,662** |

The corpus includes both sides of a case, hidden assertions, disconnect, exact budget equality, cost saturation, and a memory limit. All 287 word programs passed with sufficient budget, covering every value of widths 1, 2, 4 and 8 and samples through 4,096 bits. Among 471 single-jet programs with zero witnesses, 465 succeeded and six failed. These programs discard the jet output. The direct tests below check output bits.

The dummy transaction and zero witnesses deliberately exercise rejection. At sufficient budget HashLoop failed coverage, LastWill and OptionOffer hit assertions, and P2MS and P2PK failed jets. Both implementations nevertheless computed the same CMR for each example and for identity. For independently generated valid signatures and transaction changes, see [the separate signed-spend test](../spend/README.md).

## Oversized types

The two extra programs start from one bit and repeatedly pair a shared child with itself. The type width doubles at each step. The programs have compact descriptions even when their intermediate values cannot fit.

| Pairings | C width | C rejection | Rust rejection |
| ---: | ---: | --- | --- |
| 31 | 2,147,483,648 | `EXEC_MEMORY` | `InvalidProgram` |
| 32 | 4,294,967,295 (clipped) | `EXEC_MEMORY` | `InvalidProgram` |

Rust's type builder reports `BitWidthOverflow` above 2,147,483,647 bits. [`width_boundary`](../lean/TypeAgreement.lean) proves the first representability difference. The [native test](../admission/compare.py) requires the specific errors on both programs. These cases are outside the shared-arena premise of the admission proof and the 4,662 matching calls.

## Lower-level observations

- [Wire reads](../native/wire.rs) matched 38,093,090 operations on 1,120,385 buffer and cursor combinations. Every cursor of every zero-, one- and two-byte buffer was checked, plus natural-number boundaries and truncations. The tests compare error categories and successful read positions.
- [Compact witness hashing](../native/witness.py) matched 16,400 digests for products of 0–1,024 bits at offsets 0–15. Paired inputs vary unrelated prefix and suffix bits. This exercises the concrete C loads left abstract in [the proof](proofs.md).
- [Direct jet tests](../native/compare.py) matched all 471 Elements codes, commitment roots, prices and input/output widths. Across 368 Core and 103 Elements-specific jets the harness matched 15,754 successes and 114 rejections. Every jet has a successful case. For 28 jets it checks both success and rejection. The [34 formally compared jets](../lean/Jets.lean) form a subset.
- [Coverage flags](../admission/reference.c) matched for all 256 byte values on UNIT and CASE after translating flag positions. C exempted HIDDEN for every value.
- [Signed spends](../spend/README.md) matched nine successes and thirteen rejections, including changed signatures and fees, confidential commitments, issuance, reissuance and a height lock. Six additional wrong-representation controls demonstrate the effect of retaining the annex marker in the raw C input.

## What would make the checks fail?

[Extraction controls](../lift/test_extract.py) reject unsupported C forms and check that semantic edits reach the generated code. [Five altered definitions](../scripts/run-lean.sh) must compile and then break their corresponding proofs. They change the second child of a commitment, the strict minimum, the positive-integer width limit, the SHA-256 padding threshold and the second call mode of composition. The runner checks for the expected diagnostic.

[Six native controls](../scripts/negative-controls.sh) rebuild temporary C variants that change equality, SHA finalization, signature verification, fee totals, a written bit count or a type width. Each must produce the expected mismatch. The signed-spend controls require the known digest and verdict differences. A missing control fails the run.

These tests trust the fixture generators, adapters, external libraries, compilers and observations. Some inputs are shared, including the transaction ID and control block supplied to C. Both programs can agree on a shared mistake. No network, wallet or live funds are involved.
