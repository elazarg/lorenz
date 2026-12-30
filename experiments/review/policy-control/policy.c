// Freestanding wasm32. No allocator or C library.
typedef unsigned u32;
typedef unsigned long long u64;
typedef struct { u32 id, amount, room; } Row;
_Static_assert(sizeof(Row) == 12, "three words per row");

__attribute__((import_module("host"), import_name("limits")))
u64 limits(u32 id);  // 2^32 means missing. All u32 values are valid limits.
__attribute__((import_module("host"), import_name("publish")))
u32 publish(const Row *rows, u32 words);

enum { WATCH, UPFRONT, BEFORE_IMPORTS };
enum { DENIED, INVALID, EXHAUSTED, REFUSED, ACCEPTED, MISSING, WORK_STOP };
static u32 batch[512], used;
static Row rows[256];

__attribute__((export_name("input"))) u32 *input(void) { return batch; }
__attribute__((export_name("visits"))) u32 visits(void) { return used; }

// One visit per payment, row comparison, lookup gate or publication gate.
static int visit(u32 budget) {
    if (used == budget) return 0;
    ++used;
    return 1;
}

// Each paid lookup leaves at most one more gate to try after credit runs out.
static u32 tail(u32 count, u32 calls) {
    return (count < calls ? count : calls) + 1;
}

__attribute__((export_name("run")))
u32 run(u32 words, u32 control, u32 calls, u32 budget, u32 mode) {
    used = 0;
    if (words > 512) return DENIED;
    if (words & 1) return INVALID;
    const u32 pairs = words / 2;
    if (mode == UPFRONT && budget < pairs * (pairs+1) / 2 + tail(pairs, calls))
        return DENIED;

    u32 count = 0;
    for (u32 i = 0; i < words; i += 2) {
        if (!visit(budget)) return WORK_STOP;
        const u32 id = batch[i], amount = batch[i+1];
        if (!amount || amount > control) return INVALID;
        control -= amount;  // Every subtotal is bounded by the original control.
        u32 j = 0;
        for (; j < count; ++j) {
            if (!visit(budget)) return WORK_STOP;
            if (rows[j].id == id) break;
        }
        if (j == count) {
            rows[j].id = id;
            rows[j].amount = 0;
            ++count;
        }
        rows[j].amount += amount;
    }
    if (control) return INVALID;

    // Optional reservation once the exact number of groups is known.
    if (mode == BEFORE_IMPORTS && budget - used < tail(count, calls)) return DENIED;
    int allowed = 1;
    for (u32 j = 0; j < count; ++j) {
        if (!visit(budget)) return WORK_STOP;
        if (!calls) return EXHAUSTED;
        --calls;
        const u64 cap = limits(rows[j].id);
        if (cap > 0xffffffffu) return MISSING;
        // Even after a low cap, later queries still run in order.
        if (cap < rows[j].amount) allowed = 0;
        else rows[j].room = (u32)cap - rows[j].amount;
    }
    if (!allowed) return INVALID;
    if (!visit(budget)) return WORK_STOP;
    if (!calls) return EXHAUSTED;
    return publish(rows, 3 * count) ? ACCEPTED : REFUSED;
}
