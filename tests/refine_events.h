/* Public synthetic fixtures only. Included in a temporary copy of the C
 * reference by refine_path.py. Use the harness's opaque provider stubs.
 * Record logical blocks and relative offsets, never system addresses. */
static FILE *log_file;
static uint8_t *local_input;
enum { LOCAL = 1, SIG, KEY, LABEL, DEST };

static void word16(size_t n) {
    assert(n <= UINT16_MAX);
    fputc((int)(n & 255u), log_file);
    fputc((int)(n >> 8), log_file);
}

static void address(int block, const uint8_t *p) {
    const uint8_t *start;
    switch (block) {
        case LOCAL: start = local_input; break;
        case SIG: start = sig; break;
        case KEY: start = pk; break;
        case LABEL: start = label; break;
        case DEST: start = out; break;
        default: assert(0); return;
    }
    fputc(block, log_file);
    word16((size_t)(p - start));
}

static void item(int type, int block, const uint8_t *p, size_t n) {
    fputc(type, log_file);
    address(block, p);
    word16(n);
}

static uint16_t note_size(const uint16_t *table, size_t index) {
    assert(index < 34);
    uint16_t value = table[index];
    if (log_file) {
        fputc(7, log_file);
        fputc(6, log_file);
        word16(index);
        word16(value);
    }
    return value;
}

static uint8_t note_load(int block, const uint8_t *p) {
    uint8_t v = *p;
    if (log_file) item(1, block, p, v);
    return v;
}

static void note_store(uint8_t *p, uint8_t v) {
    *p = v;
    if (log_file) item(2, LOCAL, p, v);
}

static void note_fill(int block, uint8_t *p, int c, size_t n) {
    assert(c == 0);
    memset(p, c, n);
    if (log_file) item(3, block, p, n);
}

static void note_copy(int d, int s, uint8_t *dst, const uint8_t *src, size_t n) {
    if (d == LOCAL) local_input = dst;
    memcpy(dst, src, n);
    if (log_file) {
        item(4, d, dst, n);
        address(s, src);
    }
}

static void note_inspect(int block, const uint8_t *p, size_t n) {
    if (!log_file) return;
    item(5, block, p, n);
    assert(fwrite(p, 1, n, log_file) == n);
}

static EVP_PKEY *note_key(OSSL_LIB_CTX *lib, const char *alg, const char *props,
                          const unsigned char *p, size_t n) {
    note_inspect(KEY, p, n);
    return load_key(lib, alg, props, p, n);
}

static int note_verify(EVP_MD_CTX *c, const unsigned char *s, size_t n,
                       const unsigned char *input, size_t size) {
    note_inspect(SIG, s, n);
    note_inspect(LOCAL, input, size);
    return verify(c, s, n, input, size);
}

static void note_cleanse(void *p, size_t n) {
    if (log_file) item(6, LOCAL, p, n);
    cleanse(p, n);
}
