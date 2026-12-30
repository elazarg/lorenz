// Supplier API. Both record types use little-endian 32-bit words.
typedef unsigned u32;
typedef unsigned long long u64;
typedef struct { u32 payee, amount; } Payment;
typedef struct { u32 payee, total, limit; } Row;
_Static_assert(sizeof(Payment) == 8 && sizeof(Row) == 12, "packed word records");
#define INVALID_COUNT (~0u)

#include "supplier.c"

__attribute__((import_module("host"), import_name("limits")))
u64 limits(u32 payee);  // 2^32 means missing. All u32 values are valid.
__attribute__((import_module("host"), import_name("publish")))
u32 publish(const Row *rows, u32 words);

enum { DENIED, INVALID, EXHAUSTED, REFUSED, ACCEPTED, MISSING };
static Payment payload[256];

__attribute__((export_name("input")))
Payment *input(void) { return payload; }

__attribute__((export_name("run")))
u32 run(u32 words, u32 steps, u32 cells, u32 frames, u32 calls, u32 control) {
    if (words > 512) return DENIED;
    const u32 m = words / 2;
    if (steps < 32*m*m + 84*m + 37 || cells < words + 6*m || frames < 1)
        return DENIED;
    if (words & 1) return INVALID;

    // Give group exactly m fresh output slots on each admitted batch.
    static Row rows[256];
    for (u32 i = 0; i < m; ++i) rows[i] = (Row){0, 0, 0};
    const u32 count = group(payload, m, control, rows);
    if (count == INVALID_COUNT || count > m) return INVALID;

    // A missing key ends the scan. Low limits affect only the report.
    for (u32 i = 0; i < count; ++i) {
        if (!calls) return EXHAUSTED;
        --calls;
        const u64 cap = limits(rows[i].payee);
        if (cap > 0xffffffffu) return MISSING;
        rows[i].limit = (u32)cap;
    }
    if (report(rows, count) != 1) return INVALID;
    if (!calls) return EXHAUSTED;
    return publish(rows, 3 * count) ? ACCEPTED : REFUSED;
}
