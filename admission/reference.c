/* Test driver. Include the pinned sources to observe the two private functions. */
#include <stdio.h>
#include <stdlib.h>
#include <simplicity/elements/exec.h>
#include "elements/primitive.h"
#include "deserialize.h"
#include "typeInference.h"
#include "dag.c"
#include "eval.c"

static void require_ok(simplicity_err result) {
    if (!IS_OK(result)) {
        fprintf(stderr, "C fixture setup failed (%d)\n", result);
        exit(1);
    }
}

static void digest(sha256_midstate hash) {
    for (size_t i = 0; i < 8; i++) printf("%08x", hash.s[i]);
}

static void nodes(const dag_node *dag, const type *types, uint_fast32_t count) {
    sha256_midstate *ids = calloc(count, sizeof(*ids));
    analyses *annotations = calloc(count, sizeof(*annotations));
    if (!ids || !annotations) exit(1);

    computeIdentityHashRoots(ids, dag, types, count);
    simplicity_computeAnnotatedMerkleRoot(annotations, dag, types, count);
    for (size_t i = 0; i < count; i++) {
        if (dag[i].tag == HIDDEN) continue;
        const type *src = &types[dag[i].sourceType], *tgt = &types[dag[i].targetType];
        printf("%u %u ", src->bitSize, tgt->bitSize);
        digest(src->typeMerkleRoot);
        digest(tgt->typeMerkleRoot);
        digest(dag[i].cmr);
        digest(ids[i]);
        digest(annotations[i].annotatedMerkleRoot);
        putchar('\n');
    }
    free(annotations);
    free(ids);
}

static const char *outcome(simplicity_err code) {
    switch (code) {
    case SIMPLICITY_NO_ERROR: return "ok";
    case SIMPLICITY_ERR_EXEC_BUDGET: return "budget";
    case SIMPLICITY_ERR_OVERWEIGHT: return "minimum";
    case SIMPLICITY_ERR_EXEC_MEMORY: return "memory";
    case SIMPLICITY_ERR_EXEC_JET: return "jet";
    case SIMPLICITY_ERR_EXEC_ASSERT: return "assertion";
    case SIMPLICITY_ERR_ANTIDOS: return "coverage";
    case SIMPLICITY_ERR_UNSHARED_SUBEXPRESSION: return "sharing";
    case SIMPLICITY_ERR_CMR: return "cmr";
    default: require_ok(code); return NULL;
    }
}

/* The transaction matches ElementsEnv::dummy. Its txid and control block come from Rust. */
static void spend(const unsigned char *metadata, unsigned char *cmr,
                  const unsigned char *program, size_t len, const unsigned char *wit, size_t bytes,
                  uint32_t cost) {
    const unsigned char zero[32] = {0};
    rawElementsInput input = { .prevTxid = zero, .prevIx = UINT32_MAX, .sequence = UINT32_MAX };
    rawElementsTransaction raw = { .txid = metadata, .input = &input, .numInputs = 1, .version = 2 };
    elementsTransaction *tx = simplicity_elements_mallocTransaction(&raw);
    if (!tx) exit(1);

    const int64_t price = ((int64_t)cost + 999) / 1000;
    const int64_t limits[][2] = {{0, price}, {0, price-1}, {price, price},
                                 {0, INT64_MAX}, {INT64_MAX, INT64_MAX}, {0, 0}};
    for (size_t i = 0; i < 6; i++) {
        if (i == 5) cmr[0] ^= 1;
        rawElementsTapEnv leaf = { .controlBlock = metadata + 32, .scriptCMR = cmr };
        elementsTapEnv *tap = simplicity_elements_mallocTapEnv(&leaf);
        if (!tap) exit(1);
        simplicity_err code;
        if (!simplicity_elements_execSimplicity(&code, NULL, tx, 0, tap, zero,
                limits[i][0], limits[i][1], NULL, program, len, wit, bytes)) exit(1);
        printf("%s%s", i ? " " : "", outcome(code));
        simplicity_elements_freeTapEnv(tap);
    }
    putchar('\n');
    simplicity_elements_freeTransaction(tx);
}

static void coverage(void) {
    const dag_node tests[] = {{.tag = UNIT}, {.tag = CASE}, {.tag = HIDDEN}};
    for (size_t i = 0; i < 3; i++) {
        for (unsigned f = 0; f < 256; f++) {
            call frame = { .flags = (flags_type)f };
            simplicity_err code = antiDos(CHECK_ALL, &frame, &tests[i], 1);
            if (!IS_OK(code) && code != SIMPLICITY_ERR_ANTIDOS) exit(1);
            putchar(IS_OK(code) ? '1' : '0');
        }
    }
}

int main(int argc, char **argv) {
    if (argc == 1) { coverage(); return 0; }
    unsigned char metadata[65];
    static unsigned char program[1 << 20], witness[1 << 20];
    if (fread(metadata, 1, sizeof(metadata), stdin) != sizeof(metadata)) return 1;
    size_t len = fread(program, 1, sizeof(program), stdin);
    if (!len || !feof(stdin)) return 1;
    witness[0] = (unsigned char)atoi(argv[1]);

    combinator_counters census;
    dag_node *dag = NULL;
    type *types = NULL;
    bitstream stream = initializeBitstream(program, len);
    int_fast32_t count = simplicity_decodeMallocDag(&dag, simplicity_elements_decodeJet, &census, &stream);
    if (count <= 0) return 1;
    require_ok(simplicity_closeBitstream(&stream));
    require_ok(simplicity_mallocTypeInference(&types, simplicity_elements_mallocBoundVars, dag, count, &census));

    bitstream bits = initializeBitstream(witness, sizeof(witness));
    require_ok(simplicity_fillWitnessData(dag, types, count, &bits));
    size_t bytes = sizeof(witness) - bits.len + (bits.offset != 0);
    printf("%zu %zu\n", bytes, (size_t)UWORD_BIT);
    nodes(dag, types, count);

    ubounded cells, words, frames, cost;
    require_ok(simplicity_analyseBounds(&cells, &words, &frames, &cost, UBOUNDED_MAX,
                                         0, UBOUNDED_MAX, dag, types, count));
    printf("%u %u %u %u\n", cells, words, frames, cost);
    unsigned char cmr[32];
    sha256_fromMidstate(cmr, dag[count-1].cmr.s);
    spend(metadata, cmr, program, len, witness, bytes, cost);
    simplicity_free(types);
    simplicity_free(dag);
}
