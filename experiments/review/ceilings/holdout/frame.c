// Wire and payload counts are in little-endian 32-bit words.
typedef unsigned u32;
#define INVALID_COUNT (~0u)

#include "supplier.c"

__attribute__((import_module("host"), import_name("publish")))
u32 publish(const u32 *payload, u32 words);

enum { DENIED, INVALID, EXHAUSTED, REFUSED, ACCEPTED };
static u32 wire[4096], payload[4096];

__attribute__((export_name("input")))
u32 *input(void) { return wire; }

__attribute__((export_name("run")))
u32 run(u32 n, u32 steps, u32 cells, u32 frames, u32 calls) {
    if (n > 4096 || steps < 8*n + 11 || cells < 2*n || !frames) return DENIED;
    const u32 count = decode(wire, n, payload);
    if (count > n) return INVALID;
    if (!calls) return EXHAUSTED;
    return publish(payload, count) ? ACCEPTED : REFUSED;
}
