/* One synthetic Elements transaction per invocation. Only accept the fixture's
 * shape, explicit or committed values, and single-byte CompactSizes. */
#include <simplicity/elements/exec.h>
#include <stdlib.h>
#include "elements/txEnv.h"

static unsigned char data[1024];
static size_t pos, len;

static void require(bool ok) {
    if (!ok) {
        fprintf(stderr, "Invalid signed fixture at byte %zu\n", pos);
        exit(1);
    }
}

static const unsigned char *take(size_t n) {
    require(n <= len - pos);
    pos += n;
    return data + pos - n;
}

static uint32_t le32(void) {
    const unsigned char *p = take(4);
    return p[0] | (uint32_t)p[1] << 8 | (uint32_t)p[2] << 16 | (uint32_t)p[3] << 24;
}

static rawElementsBuffer item(void) {
    unsigned n = *take(1);
    require(n < 253);
    return (rawElementsBuffer){ .buf = take(n), .len = n };
}

static const unsigned char *amount(void) {
    const unsigned char *prefix = take(1);
    if (*prefix == 0) return NULL;
    require(*prefix == 1 || *prefix == 8 || *prefix == 9);
    take(*prefix == 1 ? 8 : 32);
    return prefix;
}

static rawElementsOutput output(void) {
    rawElementsOutput out = {0};
    out.asset = take(33);
    require(out.asset[0] == 1 || out.asset[0] == 10 || out.asset[0] == 11);
    out.value = amount();
    require(out.value && *take(1) == 0);
    out.scriptPubKey = item();
    return out;
}

static void run(const rawElementsTransaction *raw, const elementsTapEnv *tap,
                const unsigned char *genesis, const unsigned char *amr,
                rawElementsBuffer program, rawElementsBuffer sig, int64_t budget) {
    elementsTransaction *tx = simplicity_elements_mallocTransaction(raw);
    if (!tx) exit(1);
    unsigned char ihr[32];
    simplicity_err code;
    bool determined = simplicity_elements_execSimplicity(
        &code, ihr, tx, 0, tap, genesis, 0, budget, amr, program.buf, program.len, sig.buf, sig.len);
    if (!determined || (code != SIMPLICITY_NO_ERROR && code != SIMPLICITY_ERR_EXEC_JET)) {
        fprintf(stderr, "C signed spend error %d (%s)\n", code, SIMPLICITY_ERR_MSG(code));
        exit(1);
    }

    /* The internal cache is only for observing the actual signing digest. */
    sha256_midstate hash;
    sha256_toMidstate(hash.s, genesis);
    txEnv env = simplicity_elements_build_txEnv(tx, tap, &hash, 0);
    for (size_t i = 0; i < 8; ++i) printf("%08x", env.sigAllHash.s[i]);
    if (code == SIMPLICITY_NO_ERROR) {
        printf(" ok ");
        for (size_t i = 0; i < sizeof(ihr); ++i) printf("%02x", ihr[i]);
        putchar('\n');
    } else {
        puts(" jet");
    }
    simplicity_elements_freeTransaction(tx);
}

int main(void) {
    len = fread(data, 1, sizeof(data), stdin);
    require(feof(stdin) && !ferror(stdin));
    const unsigned char *genesis = take(32);
    const unsigned char *txid = take(32);
    const unsigned char *amr = take(32);
    rawElementsOutput spent = output();

    rawElementsInput in = { .txo = { spent.asset, spent.value, spent.scriptPubKey } };
    rawElementsOutput out[2];
    rawElementsTransaction tx = { .txid = txid, .input = &in, .numInputs = 1,
                                  .output = out, .numOutputs = 2 };
    tx.version = le32();
    require(*take(1) == 1 && *take(1) == 1); /* witness flag and input count */
    in.prevTxid = take(32);
    uint32_t index = le32();
    require(!(index & (1u << 30))); /* no pegin */
    in.prevIx = index & 0x3fffffff;
    in.scriptSig = item();
    in.sequence = le32();
    if (index & (1u << 31)) {
        in.issuance.blindingNonce = take(32);
        in.issuance.assetEntropy = take(32);
        in.issuance.amount = amount();
        in.issuance.inflationKeys = amount();
    }
    require(*take(1) == 2);
    out[0] = output();
    out[1] = output();
    tx.lockTime = le32();

    require(*take(1) == 0 && *take(1) == 0); /* no issuance proofs */
    size_t start = pos;
    unsigned count = *take(1);
    require(count == 4 || count == 5);
    rawElementsBuffer sig = item();
    rawElementsBuffer program = item();
    rawElementsBuffer cmr = item();
    rawElementsBuffer control = item();
    require(sig.len == 64 && cmr.len == 32 && control.len == 33);
    rawElementsBuffer annex = {0}, payload;
    if (count == 5) {
        annex = item();
        require(annex.len && annex.buf[0] == 0x50);
        payload = (rawElementsBuffer){ .buf = annex.buf + 1, .len = annex.len - 1 };
        in.annex = &payload;
    }
    int64_t budget = 50 + (int64_t)(pos - start);
    for (int i = 0; i < 5; ++i) require(*take(1) == 0); /* pegin and output proofs */
    require(pos == len);

    rawElementsTapEnv leaf = { .controlBlock = control.buf, .scriptCMR = cmr.buf };
    elementsTapEnv *tap = simplicity_elements_mallocTapEnv(&leaf);
    if (!tap) return 1;
    run(&tx, tap, genesis, amr, program, sig, budget);
    if (count == 5) {
        in.annex = &annex; /* Deliberately retain the marker for a second execution. */
        run(&tx, tap, genesis, amr, program, sig, budget);
    }
    simplicity_elements_freeTapEnv(tap);
}
