# Program inputs

[SHA256SUMS](SHA256SUMS) covers the exact base64 files, including line endings. They are committed program disclosures, with no private keys or transaction witnesses.

| Directory | Source |
| --- | --- |
| HashLoop, LastWill, P2MS, P2PK | [simplicity2lean examples at 5eacda6](https://github.com/KyrylR/simplicity2lean/tree/5eacda64ec518590014f2c4e23b9a09b50f167c7/lean/Examples), each from the corresponding `Program.base64`. [License](https://github.com/KyrylR/simplicity2lean/blob/5eacda64ec518590014f2c4e23b9a09b50f167c7/LICENSE) includes the MIT notice for the SimplicityHL v0.10.0 examples. |
| OptionOffer | [simplicity-contracts at 40be30b](https://github.com/BlockstreamResearch/simplicity-contracts/blob/40be30bb24a0bb524c3a2cc9ab1e4ced5ef09f13/lean/Contracts/OptionOffer/Program.base64), [MIT or Apache-2.0](https://github.com/BlockstreamResearch/simplicity-contracts/blob/40be30bb24a0bb524c3a2cc9ab1e4ced5ef09f13/Cargo.toml#L8). |

To add a program, supply a canonical, well-typed, maximally shared disclosure with a compact all-zero witness that can be decoded at the computed length. The test uses a dummy transaction. Failure of the contract's own checks is a valid observation. The reader expects one program per file, with its parent directory as the example name. Use only trusted fixtures. The harness is a test driver for a restricted input domain.
