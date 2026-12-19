/* Public test fixtures only. The ids 1 and 2 denote a load and a store. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static FILE *records;
static uint8_t *origin;

static void note_byte(uint8_t kind, const uint8_t *p, uint8_t value) {
    size_t pos = (size_t)(p - origin);
    if (pos > UINT16_MAX) abort();
    uint8_t event[] = {kind, (uint8_t)pos, (uint8_t)(pos >> 8), value};
    if (fwrite(event, 1, sizeof event, records) != sizeof event) abort();
}

static void observed_set(uint8_t *p, uint8_t value) {
    *p = value;
    note_byte(2, p, value);
}

static void observed_or(uint8_t *p, uint8_t mask) {
    uint8_t old = *p;
    note_byte(1, p, old);
    observed_set(p, (uint8_t)(old | mask));
}

#ifdef RECORD_HINTS
static void observed_and(uint8_t *p, uint8_t mask) {
    uint8_t old = *p;
    note_byte(1, p, old);
    observed_set(p, (uint8_t)(old & mask));
}
#endif
