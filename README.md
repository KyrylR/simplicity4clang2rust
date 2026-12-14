# simplicity4clang2rust

[![CI](https://github.com/KyrylR/simplicity4clang2rust/actions/workflows/ci.yml/badge.svg)](https://github.com/KyrylR/simplicity4clang2rust/actions/workflows/ci.yml)

Where do [Simplicity C](https://github.com/BlockstreamResearch/simplicity/tree/4e0beb5947b7e75ee7974d82a1447e89a0b4b5d6/C) and [rust4simplicity](https://github.com/KyrylR/rust4simplicity/tree/ee9a7c358ac748661443b80e1655991d15ac8760) agree? This repository compares the two implementations at [fixed revisions](upstream.lock). It contains the extraction, Lean proofs and native tests. Neither project needs a patch.

**The strongest guarantees apply to individual operations and to programs whose typed interpretation is already known.** For example, [`rust_node_eq`](lean/RustAgreement.lean) compares commitment bytes for 13 tags and arbitrary child digests. [`rust_admission_eq`](lean/RustAdmission.lean) compares resource bounds and the admission decision across a well-formed arena. Proving that both decoders build that same arena from arbitrary bytes remains open.

## What differed

- **Oversized types.** Both implementations reject the two boundary programs. C reports an execution memory limit. Rust rejects the type earlier and reports an invalid program. [See the widths and proof](docs/evidence.md#oversized-types).
- **Annex representation.** The [Elements caller](https://github.com/ElementsProject/elements/blob/3c40bb994720616841715448cb9957ada984c556/src/script/interpreter.cpp#L2594-L2601) and Rust strip one marker before hashing. Matched inputs gave identical signing digests and verdicts. Giving raw C the marker as well changed four of six control verdicts. [See the signed transactions](spend/README.md).

The native suite found no opposite accept/reject verdict on corresponding inputs. This is finite evidence. It does not establish consensus equivalence for arbitrary transactions.

## How to read the evidence

Open [the HTML guide](docs/guide/index.html) locally to follow a commitment proof, try the budget limits and compare the two annex inputs.

| Question | Start here |
| --- | --- |
| Which functions are proved, and under what assumptions? | [Proof map and trust boundary](docs/proofs.md) |
| Which behaviors were observed in compiled code? | [Native corpus, differences and controls](docs/evidence.md) |
| Which bytes does a caller pass for a signed spend? | [Annex and signature checks](spend/README.md) |
| How does CI detect a changed proof or translation? | [Workflow](.github/workflows/ci.yml), [Lean runner](scripts/run-lean.sh) and [audit](lean/Audit.lean) |

## Reproduce

Use an Apple Silicon Mac with Git, the Xcode command line tools and Nix with flakes enabled. The pinned Rust project supplies the development environment. The first run downloads dependencies and builds Lean packages. Run from the repository root.

```sh
./check connector
```

Run `./check` for all three checks or select one command below.

| Command | Work performed |
| --- | --- |
| `./check connector` | Regenerate the C definitions, compare them byte for byte, build and replay every connector proof, run native comparisons and mutation tests. Uses the Rust extraction committed at the pin. |
| `./check upstream` | Regenerate the Rust extraction with Hax, Charon and Aeneas. Build Track A and the standalone specification, check for drift, audit and replay proofs. |
| `./check binary` | Run upstream Track B. Relink the selected AArch64 routines, compare the extracted program, check the binary proofs and replay them. Its scope is independent of the C proofs. |

[CI](.github/workflows/ci.yml) runs the connector and binary checks independently. A cold Track A build and replay together can exceed a runner’s six-hour limit. The upstream job builds the modules, checks extraction drift and saves the compiled files with any extraction diagnostics. A second runner checks the archive checksum and runs the full upstream audit and kernel replay on those files. Only use replay archives from a trusted build. Locally, `./check upstream` runs both stages in the same checkout.

For a shorter iteration use `./check lean` or `./check native`. To add a trusted local example, pass a path such as `./check native path/to/Example/Program.base64`. The [fixture requirements](fixtures/README.md) matter because the harness also tries to spend the program.

By default the runner fetches a detached Rust checkout under `.deps/` and verifies the C tarball by SHA-256 before unpacking it into temporary storage. To reuse inputs, set `RUST4SIMPLICITY_DIR` to a clean, disposable checkout at the exact pin and `SIMPLICITY_C_ARCHIVE` to the matching tarball. The upstream jobs regenerate files in the checkout. Use the default location to keep development files separate. Set `JET_REPORT_PATH` to an absolute file name for a per-jet JSON report.

## Updating a pin

Review both source diffs and the [translation assumptions](docs/proofs.md) before updating [upstream.lock](upstream.lock). Move the old dependency checkout aside or point to the new revision. Regenerate the affected `lean/*C.lean` files using the commands in [run-lean.sh](scripts/run-lean.sh). Keep the generated headers. Add new proofs to [Audit.lean](lean/Audit.lean) in dependency order. Run all three checks and explain changes to the evidence, including differences on rejection.

## License

[MIT or Apache-2.0](LICENSE) for original work. The translated C fragments retain the [reference license](LICENSE.reference), including the Bitcoin Core developers' 2014–2018 notice for the SHA-256 implementation. [Program sources and licenses](fixtures/README.md) are listed separately.
