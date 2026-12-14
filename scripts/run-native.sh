#!/usr/bin/env bash
# Called by check.sh with the pinned C source and a disposable build directory.
set -euo pipefail
base=$(cd "$(dirname "$0")/.." && pwd)
source_dir=$1
tmp=$2
shift 2

rustfmt --edition 2024 --check native/{digests,vectors,wire}.rs admission/spend.rs spend/compare.rs
rustup toolchain install 1.88.0 --profile minimal --no-self-update
cargo +1.88.0 build --locked --manifest-path "$RUST4SIMPLICITY_DIR/rust/Cargo.toml" \
    -p rust4simplicity -p simplicity-core --features rust4simplicity/test-utils --target-dir "$tmp/build"
libs="$tmp/build/debug"
build_driver() {
    local file=$1 output=$2
    shift 2
    rustc +1.88.0 --edition 2024 -Dwarnings "$base/$file" -L dependency="$libs/deps" \
        --extern simplicity="$libs/libsimplicity.rlib" --extern simplicity_core="$libs/libsimplicity_core.rlib" \
        -o "$tmp/$output" "$@"
}

shared=(bitstream.c cmr.c deserialize.c frame.c jets.c jets-secp256k1.c rsort.c
        sha256.c type.c typeInference.c elements/{env,exec,ops,elementsJets,primitive,cmr,txEnv}.c)
build_reference() (
    cd "$1"
    clang -std=c11 -shared -fPIC -O2 -DNO_SHA_NI_FLAG -I. -Iinclude "$base/native/reference.c" \
        dag.c eval.c "${shared[@]}" -o "$2/reference.so"
)

build_reference "$source_dir" "$tmp"
(
    cd "$source_dir"
    clang -std=c11 -O2 -Iinclude -c bitstream.c -o "$tmp/bitstream.o"
    # The admission driver includes dag.c and eval.c to observe internal rows.
    clang -std=c11 -O2 -DNO_SHA_NI_FLAG -I. -Iinclude "$base/admission/reference.c" \
        "${shared[@]}" -o "$tmp/c-spend"
    clang -std=c11 -O2 -DNO_SHA_NI_FLAG -I. -Iinclude "$base/spend/reference.c" \
        dag.c eval.c "${shared[@]}" -o "$tmp/c-signed"
)

build_driver admission/spend.rs rust-spend
build_driver native/vectors.rs vectors
build_driver native/digests.rs digests
build_driver native/wire.rs wire -O -C link-arg="$tmp/bitstream.o"
"$tmp/wire"
build_driver spend/compare.rs rust-signed
"$tmp/rust-signed" "$tmp/c-signed"
python3 "$base/native/witness.py" "$tmp"
shasum -a 256 -c fixtures/SHA256SUMS
programs=(fixtures/*/Program.base64 "$@")
python3 "$base/admission/compare.py" "$tmp" "${programs[@]}"
python3 "$base/native/compare.py" "$tmp" "${programs[@]}"

source "$base/scripts/negative-controls.sh"
