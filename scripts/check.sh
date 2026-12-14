#!/usr/bin/env bash
set -euo pipefail
base=$(cd "$(dirname "$0")/.." && pwd)
cd "$base"
source upstream.lock
mode=$1
shift
repo=$RUST4SIMPLICITY_DIR
export PYTHONDONTWRITEBYTECODE=1
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-4}

check_rust_tree() {
    git -C "$repo" diff --exit-code HEAD
    local extra
    extra=$(git -C "$repo" ls-files --others --exclude-standard -- rust formal/scripts)
    if [[ -n $extra ]]; then
        echo "Untracked Rust or proof inputs in the dependency" >&2
        echo "$extra" >&2
        exit 1
    fi
}

check_rust_tree
if [[ $mode == all || $mode == upstream ]]; then
    (
        cd "$repo"
        just lean
        just spec-check
        check_rust_tree
        just verify-hygiene
    )
fi
if [[ $mode == all || $mode == binary ]]; then
    (
        cd "$repo"
        just bin-check
        check_rust_tree
    )
fi
if [[ $mode == upstream || $mode == binary ]]; then exit 0; fi

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
archive=${SIMPLICITY_C_ARCHIVE:-"$tmp/upstream.tar.gz"}
if [[ -z ${SIMPLICITY_C_ARCHIVE:-} ]]; then
    curl -fsSL --retry 3 "https://codeload.github.com/BlockstreamResearch/simplicity/tar.gz/$C_COMMIT" -o "$archive"
fi
printf '%s  %s\n' "$C_SHA256" "$archive" | shasum -a 256 -c -
tar -xzf "$archive" -C "$tmp" "simplicity-$C_COMMIT/C"
source_dir="$tmp/simplicity-$C_COMMIT/C"
echo "Checking BlockstreamResearch/simplicity $C_COMMIT"

if [[ $mode != native ]]; then bash scripts/run-lean.sh "$source_dir" "$tmp"; fi
if [[ $mode != lean ]]; then bash scripts/run-native.sh "$source_dir" "$tmp" "$@"; fi
check_rust_tree
