// Bin and hold lengths are in little-endian 32-bit words.
typedef unsigned u32;
#define INVALID_COUNT (~0u)

#include "supplier.c"

__attribute__((import_module("host"), import_name("publish")))
u32 publish(const u32 *payload, u32 words);

enum { DENIED, INVALID, EXHAUSTED, REFUSED, ACCEPTED };
static u32 words[9600 + 128];

__attribute__((export_name("input")))
u32 *input(void) { return words; }

__attribute__((export_name("run")))
u32 run(u32 n, u32 steps, u32 cells, u32 frames, u32 calls, u32 h, u32 level) {
    if (n > 9600 || h > 128) return DENIED;
    const u32 rows = n / 3;
    if (steps < (11*h + 64)*rows + 16*h + 36 || cells < n + h + 2*rows || !frames)
        return DENIED;
    if (n % 3) return INVALID;
    const u32 count = restock(words, rows, words + 9600, h, level);
    if (count > rows) return INVALID;
    if (!calls) return EXHAUSTED;
    return publish(words, 2*count) ? ACCEPTED : REFUSED;
}
