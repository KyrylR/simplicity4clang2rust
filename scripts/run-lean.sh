#!/usr/bin/env bash
set -euo pipefail
base=$(cd "$(dirname "$0")/.." && pwd)
repo=$RUST4SIMPLICITY_DIR
source_dir=$1
tmp=$2
# The Darwin Nix wrapper adds library search paths even to syntax-only AST probes.
export NIX_CFLAGS_COMPILE="${NIX_CFLAGS_COMPILE:-} -Wno-unused-command-line-argument"
# Keep source-level memcpy and memset calls visible to the AST reader.
export NIX_HARDENING_ENABLE="${NIX_HARDENING_ENABLE:-}"
NIX_HARDENING_ENABLE=${NIX_HARDENING_ENABLE//fortify3/}
NIX_HARDENING_ENABLE=${NIX_HARDENING_ENABLE//fortify/}
mkdir "$tmp/olean" "$tmp/mutant"
python3 "$base/lift/extract_bounded.py" "$source_dir" > "$tmp/BoundedC.lean"
python3 "$base/lift/extract.py" "$source_dir" > "$tmp/ReferenceC.lean"
python3 "$base/lift/extract_admission.py" "$source_dir" > "$tmp/AdmissionC.lean"
python3 "$base/lift/extract_types.py" "$source_dir" > "$tmp/TypeC.lean"
python3 "$base/lift/extract_roots.py" "$source_dir" > "$tmp/RootsC.lean"
python3 "$base/lift/extract_machine.py" "$source_dir" > "$tmp/MachineC.lean"
python3 "$base/lift/extract_wire.py" "$source_dir" > "$tmp/WireC.lean"
python3 "$base/lift/extract_witness.py" "$source_dir" > "$tmp/WitnessC.lean"
for file in "$base"/lean/*C.lean; do
    diff -u "$file" "$tmp/${file##*/}"
done
echo "All generated Lean modules match the pinned C extraction"
python3 "$base/lift/test_extract.py" "$source_dir" "$tmp/mutant"

python3 "$base/scripts/modules.py" "$base/lean" > "$tmp/modules"
LC_ALL=C awk -v strip_strings=1 -f "$repo/formal/scripts/lint_lean.awk" "$base"/lean/*.lean > "$tmp/code"
if LC_ALL=C grep -Ew 'sorry|admit|axiom|opaque|unsafe|partial|native_decide|bv_decide|implemented_by|extern|skipKernelTC|ofReduceBool|trustCompiler' "$tmp/code"; then
    exit 1
fi

(
    cd "$repo/rust/crates/core/proofs/lean"
    if [[ ! -d .lake/packages/mathlib/.lake/build/lib/lean ]]; then lake exe cache get; fi
    lake build --wfail SimplicityCore.Spec.Paper.TailBounds \
        SimplicityCore.Verification.{Merkle,Analysis,Jets,AdmissionFold,CodecSpan,CodecValue,TrackedBitMachine,BitMachine}
    LEAN_PATH="$tmp/olean:$(lake env printenv LEAN_PATH)"
    export LEAN_PATH
    modules=()
    while IFS= read -r mod; do modules+=("$mod"); done < "$tmp/modules"
    for mod in "${modules[@]}"; do
        lean -DwarningAsError=true --root="$base/lean" -o "$tmp/olean/$mod.olean" "$base/lean/$mod.lean"
    done
    lean -DwarningAsError=true "$base/lean/Audit.lean"
    leanchecker --verbose "${modules[@]}"

    # Each control compiles its changed dependencies before testing the original proof.
    # Require the expected disagreement so a failed import or a timeout cannot count.
    expect_failure() (
        local model=$1 proof=$2 diagnostic=$3 dependency
        shift 3
        local bad="$tmp/mutant/$model"
        mkdir "$bad"
        export LEAN_PATH="$bad:$LEAN_PATH"
        lean -Dlinter.unusedVariables=false --root="$tmp/mutant" -o "$bad/$model.olean" "$tmp/mutant/$model.lean"
        for dependency in "$@"; do
            lean -DwarningAsError=true --root="$base/lean" -o "$bad/$dependency.olean" "$base/lean/$dependency.lean"
        done
        if lean "$base/lean/$proof.lean" > "$bad/log" 2>&1; then
            echo "$proof accepted the $model mutation" >&2
            exit 1
        fi
        grep -m1 -F "$diagnostic" "$bad/log" || { cat "$bad/log" >&2; exit 1; }
        echo "$proof rejected the $model mutation"
    )

    expect_failure ReferenceC Commitments 'hash cmr_compIV l l = hash Merkle.cmrCompIv l r' Compression
    expect_failure AdmissionC AdmissionRules 't.cost < lo * 1000'
    expect_failure WireC WireNatural 'n ≤ 29' WireBits
    expect_failure WitnessC Witness '≤ 448'
    expect_failure MachineC Machine 'case comp'
)
