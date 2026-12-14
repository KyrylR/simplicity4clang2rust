/* Only the tests bridge the native frame and transaction representations to byte strings. */
#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#include <simplicity/elements/cmr.h>
#include <simplicity/elements/env.h>

#include "elements/primitive.h"
#include "elements/txEnv.h"
#include "jets.h"
#include "sha256.h"
#include "simplicity_alloc.h"
#include "typeInference.h"

enum {
    MAX_IN_BITS = 5120,
    MAX_OUT_BITS = 1280,
    MAX_ENV_ITEMS = 256,
};

typedef struct env_handle {
    elementsTransaction *tx;
    elementsTapEnv *tap;
    txEnv env;
} env_handle;

typedef struct cursor {
    const unsigned char *ptr;
    size_t left;
} cursor;

static bool take_bytes(cursor *c, size_t n, const unsigned char **out) {
    if (c->left < n) return false;
    *out = c->ptr;
    c->ptr += n;
    c->left -= n;
    return true;
}

static bool take_u8(cursor *c, unsigned char *out) {
    const unsigned char *p = NULL;
    if (!take_bytes(c, 1, &p)) return false;
    *out = p[0];
    return true;
}

static bool take_u32(cursor *c, uint32_t *out) {
    const unsigned char *p = NULL;
    if (!take_bytes(c, 4, &p)) return false;
    *out = ((uint32_t)p[0] << 24)
         | ((uint32_t)p[1] << 16)
         | ((uint32_t)p[2] << 8)
         | (uint32_t)p[3];
    return true;
}

static bool take_buf(cursor *c, rawElementsBuffer *out) {
    uint32_t len = 0;
    const unsigned char *buf = NULL;
    if (!take_u32(c, &len) || !take_bytes(c, len, &buf)) return false;
    out->buf = len ? buf : NULL;
    out->len = len;
    return true;
}

static bool take_opt_bytes(cursor *c, size_t n, const unsigned char **out) {
    unsigned char present = 0;
    if (!take_u8(c, &present)) return false;
    if (present == 0) {
        *out = NULL;
        return true;
    }
    if (present != 1) return false;
    return take_bytes(c, n, out);
}

static bool take_raw_conf(cursor *c, const unsigned char **out) {
    return take_opt_bytes(c, 33, out);
}

static bool take_raw_amt(cursor *c, const unsigned char **out) {
    unsigned char kind = 0;
    if (!take_u8(c, &kind)) return false;
    if (kind == 0) {
        *out = NULL;
        return true;
    }
    if (kind == 1) {
        if (!take_bytes(c, 9, out)) return false;
        return (*out)[0] == 0x01;
    }
    if (kind == 2) {
        if (!take_bytes(c, 33, out)) return false;
        return (*out)[0] == 0x08 || (*out)[0] == 0x09;
    }
    return false;
}

static bool read_input(cursor *c, rawElementsInput *in, rawElementsBuffer *annex_slot) {
    unsigned char has_annex = 0;
    if (!take_bytes(c, 32, &in->prevTxid)) return false;
    if (!take_u32(c, &in->prevIx)) return false;
    if (!take_u32(c, &in->sequence)) return false;
    if (!take_opt_bytes(c, 32, &in->pegin)) return false;
    if (!take_u8(c, &has_annex)) return false;
    if (has_annex == 1) {
        if (!take_buf(c, annex_slot)) return false;
        in->annex = annex_slot;
    } else if (has_annex == 0) {
        in->annex = NULL;
    } else {
        return false;
    }
    if (!take_buf(c, &in->scriptSig)) return false;
    if (!take_raw_conf(c, &in->txo.asset)) return false;
    if (!take_raw_amt(c, &in->txo.value)) return false;
    if (!take_buf(c, &in->txo.scriptPubKey)) return false;
    if (!take_bytes(c, 32, &in->issuance.blindingNonce)) return false;
    if (!take_bytes(c, 32, &in->issuance.assetEntropy)) return false;
    if (!take_raw_amt(c, &in->issuance.amount)) return false;
    if (!take_raw_amt(c, &in->issuance.inflationKeys)) return false;
    if (!take_buf(c, &in->issuance.amountRangePrf)) return false;
    if (!take_buf(c, &in->issuance.inflationKeysRangePrf)) return false;
    return true;
}

static bool read_output(cursor *c, rawElementsOutput *out) {
    if (!take_raw_conf(c, &out->asset)) return false;
    if (!take_raw_amt(c, &out->value)) return false;
    if (!take_raw_conf(c, &out->nonce)) return false;
    if (!take_buf(c, &out->scriptPubKey)) return false;
    if (!take_buf(c, &out->surjectionProof)) return false;
    if (!take_buf(c, &out->rangeProof)) return false;
    return true;
}

env_handle *make_env(const unsigned char *blob, size_t len) {
    if (!blob) return NULL;
    cursor cur = { .ptr = blob, .left = len };
    uint32_t version = 0, lock_time = 0, ix = 0, num_inputs = 0, num_outputs = 0;
    const unsigned char *txid = NULL, *genesis = NULL, *script_cmr = NULL, *control_block = NULL;
    unsigned char path_len = 0;

    if (!take_u32(&cur, &version)) return NULL;
    if (!take_u32(&cur, &lock_time)) return NULL;
    if (!take_u32(&cur, &ix)) return NULL;
    if (!take_bytes(&cur, 32, &txid)) return NULL;
    if (!take_bytes(&cur, 32, &genesis)) return NULL;
    if (!take_bytes(&cur, 32, &script_cmr)) return NULL;
    if (!take_u8(&cur, &path_len) || path_len > 128) return NULL;
    if (!take_bytes(&cur, 33 + 32 * (size_t)path_len, &control_block)) return NULL;
    if (!take_u32(&cur, &num_inputs) || num_inputs == 0 || num_inputs > MAX_ENV_ITEMS) return NULL;
    if (!take_u32(&cur, &num_outputs) || num_outputs > MAX_ENV_ITEMS) return NULL;
    if (ix >= num_inputs) return NULL;

    rawElementsInput *inputs = calloc(num_inputs, sizeof(*inputs));
    rawElementsBuffer *annexes = calloc(num_inputs, sizeof(*annexes));
    rawElementsOutput *outputs = num_outputs ? calloc(num_outputs, sizeof(*outputs)) : NULL;
    if (!inputs || !annexes || (num_outputs && !outputs)) {
        free(inputs);
        free(annexes);
        free(outputs);
        return NULL;
    }

    bool ok = true;
    for (uint32_t i = 0; ok && i < num_inputs; ++i) {
        ok = read_input(&cur, &inputs[i], &annexes[i]);
    }
    for (uint32_t i = 0; ok && i < num_outputs; ++i) {
        ok = read_output(&cur, &outputs[i]);
    }
    ok = ok && cur.left == 0;

    env_handle *handle = NULL;
    if (ok) {
        rawElementsTransaction raw_tx = {
            .txid = txid,
            .input = inputs,
            .output = outputs,
            .numInputs = num_inputs,
            .numOutputs = num_outputs,
            .version = version,
            .lockTime = lock_time,
        };
        rawElementsTapEnv raw_tap = {
            .controlBlock = control_block,
            .scriptCMR = script_cmr,
            .pathLen = path_len,
        };
        elementsTransaction *tx = simplicity_elements_mallocTransaction(&raw_tx);
        elementsTapEnv *tap = simplicity_elements_mallocTapEnv(&raw_tap);
        if (tx && tap) {
            handle = malloc(sizeof(*handle));
        }
        if (handle) {
            sha256_midstate genesis_hash;
            sha256_toMidstate(genesis_hash.s, genesis);
            handle->tx = tx;
            handle->tap = tap;
            handle->env = simplicity_elements_build_txEnv(tx, tap, &genesis_hash, ix);
        } else {
            simplicity_elements_freeTransaction(tx);
            simplicity_elements_freeTapEnv(tap);
        }
    }

    free(inputs);
    free(annexes);
    free(outputs);
    return handle;
}

void free_env(env_handle *handle) {
    if (!handle) return;
    simplicity_elements_freeTransaction(handle->tx);
    simplicity_elements_freeTapEnv(handle->tap);
    free(handle);
}

int program_root(const unsigned char *program, size_t length, unsigned char out[32]) {
    simplicity_err error;
    if (!simplicity_elements_computeCmr(&error, out, program, length)) return -1;
    return error;
}

jet_ptr decode(const unsigned char code[8], unsigned bits, unsigned char root[32],
               unsigned *cost, unsigned *in_bits, unsigned *out_bits) {
    bitstream stream = initializeBitstream(code, 8);
    dag_node node = {0};
    if (simplicity_elements_decodeJet(&node, &stream) != SIMPLICITY_NO_ERROR) return NULL;
    if ((8 - stream.len) * 8 + stream.offset != bits) return NULL;

    combinator_counters census = {0};
    type *type_dag = NULL;
    if (simplicity_mallocTypeInference(
            &type_dag, simplicity_elements_mallocBoundVars, &node, 1, &census)
        != SIMPLICITY_NO_ERROR
        || !type_dag) {
        return NULL;
    }

    *in_bits = (unsigned)type_dag[node.sourceType].bitSize;
    *out_bits = (unsigned)type_dag[node.targetType].bitSize;
    simplicity_free(type_dag);

    sha256_fromMidstate(root, node.cmr.s);
    *cost = node.cost;
    return node.jet;
}

static void load_frame(frameItem *dst, const unsigned char *bytes, unsigned bits) {
    unsigned full = bits / 8;
    unsigned rem = bits % 8;
    if (full > 0) write8s(dst, bytes, full);
    for (unsigned i = 0; i < rem; ++i) {
        writeBit(dst, (bytes[full] >> (7 - i)) & 1);
    }
}

static void dump_frame(unsigned char *bytes, frameItem *src, size_t bits) {
    size_t full = bits / 8;
    size_t rem = bits % 8;
    if (full > 0) read8s(bytes, full, src);
    if (rem > 0) {
        unsigned char tail = 0;
        for (size_t i = 0; i < rem; ++i) {
            tail |= (unsigned char)(readBit(src) << (7 - i));
        }
        bytes[full] = tail;
    }
}

int run_jet(jet_ptr jet, const env_handle *handle, unsigned in_bits, unsigned out_bits,
            const unsigned char *in_bytes, unsigned char *out_bytes) {
    if (!jet || in_bits > MAX_IN_BITS || out_bits > MAX_OUT_BITS) return -2;
    if ((in_bits > 0 && !in_bytes) || (out_bits > 0 && !out_bytes)) return -2;

    UWORD input[ROUND_UWORD(MAX_IN_BITS) + 1] = {0};
    UWORD output[ROUND_UWORD(MAX_OUT_BITS + UWORD_BIT) + 1] = {0};
    frameItem src_w = initWriteFrame(in_bits, input + ROUND_UWORD(in_bits));
    load_frame(&src_w, in_bytes, in_bits);
    frameItem src = initReadFrame(in_bits, input);

    size_t cap = (size_t)out_bits + UWORD_BIT;
    frameItem dst = initWriteFrame(cap, output + ROUND_UWORD(cap));
    const txEnv *env = handle ? &handle->env : NULL;
    if (!jet(&dst, src, env)) return -1;
    if (dst.offset > cap) return -2;

    size_t written = cap - dst.offset;
    if (written == out_bits && written > 0) {
        frameItem result = initReadFrame(cap, output);
        dump_frame(out_bytes, &result, written);
    }
    return (int)written;
}
