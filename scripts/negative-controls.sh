# Sourced by run-native.sh. Mutate only the temporary C copies.
run_mutant() {
    local label=$1
    local rel_file=$2
    local old_snippet=$3
    local new_snippet=$4
    local expected_err=$5
    local work="$tmp/case-$label"

    mkdir -p "$work"
    cp -R "$source_dir" "$work/C"
    python3 - "$work/C/$rel_file" "$old_snippet" "$new_snippet" <<'PY'
import pathlib, sys
path = pathlib.Path(sys.argv[1])
old, new = sys.argv[2], sys.argv[3]
text = path.read_text()
count = text.count(old)
if count != 1:
    raise SystemExit(f"expected 1 occurrence in {path}, found {count}")
path.write_text(text.replace(old, new, 1))
PY

    build_reference "$work/C" "$work"
    cp "$tmp/vectors" "$work/vectors"

    if env -u JET_REPORT_PATH python3 "$base/native/compare.py" "$work" > "$work/out.log" 2>&1; then
        echo "FAIL: mutant $label unexpectedly passed" >&2
        exit 1
    fi
    if ! grep -Fq "$expected_err" "$work/out.log"; then
        echo "FAIL: mutant $label failed with unexpected message:" >&2
        cat "$work/out.log" >&2
        exit 1
    fi
    local msg
    msg=$(grep -F "$expected_err" "$work/out.log" | tail -n 1)
    echo "PASS [$label]: rejected ($msg)"
}

run_mutant \
    "eq_256_last_word" \
    "jets.c" \
    $'  for (int i = 0; i < 8; ++i) {\n    if (arr[i] != arr[i+8]) {' \
    $'  for (int i = 0; i < 7; ++i) {\n    if (arr[i] != arr[i+8]) {' \
    "eq_256("

run_mutant \
    "ctx8_finalize_overflow" \
    "jets.c" \
    $'  if (!simplicity_read_sha256_context(&ctx, &src)) return false;\n\n  sha256_finalize(&ctx);' \
    $'  (void)simplicity_read_sha256_context(&ctx, &src);\n\n  sha256_finalize(&ctx);' \
    "sha_256_ctx_8_finalize("

run_mutant \
    "bip340_verify_accept" \
    "jets-secp256k1.c" \
    "  return secp256k1_schnorrsig_verify(sig, msg, sizeof(msg), &pubkey);" \
    "  (void)sig; (void)msg; return true;" \
    "bip_0340_verify("

run_mutant \
    "total_fee_off_by_one" \
    "elements/elementsJets.c" \
    "  simplicity_write64(dst, lookup_fee(&assetid, env->tx->feeOutputs, env->tx->numFees));" \
    "  simplicity_write64(dst, lookup_fee(&assetid, env->tx->feeOutputs, env->tx->numFees) + 1);" \
    "total_fee("

run_mutant \
    "output_is_fee_bit_length" \
    "elements/elementsJets.c" \
    $'  if (writeBit(dst, i < env->tx->numOutputs)) {\n    writeBit(dst, isFee(&env->tx->output[i]));\n  } else {\n    skipBits(dst, 1);\n  }' \
    $'  if (writeBit(dst, i < env->tx->numOutputs)) {\n    writeBit(dst, isFee(&env->tx->output[i]));\n  }' \
    "wrote 1 bits in C, expected 2"

run_mutant \
    "eq_256_type_width" \
    "elements/primitiveJetNode.inc" \
    $', .jet = simplicity_eq_256\n, .cmr = {{0x778d1506u, 0xc735d277u, 0x6b950facu, 0xefc159b6u, 0x78dec038u, 0x28cf0273u, 0xeeea64a9u, 0xda98c12cu}}\n, .sourceIx = ty_w512\n, .targetIx = ty_b' \
    $', .jet = simplicity_eq_256\n, .cmr = {{0x778d1506u, 0xc735d277u, 0x6b950facu, 0xefc159b6u, 0x78dec038u, 0x28cf0273u, 0xeeea64a9u, 0xda98c12cu}}\n, .sourceIx = ty_w512\n, .targetIx = ty_u' \
    "eq_256 metadata mismatch"

echo "All 6 negative-control C mutations were caught by the native differential harness."
