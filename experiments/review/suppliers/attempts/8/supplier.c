static u32 group(const Payment *batch, u32 n, u32 control, Row *out) {
    if (n == 0) return control == 0 ? 0 : INVALID_COUNT;

    const u32 first = batch[0].payee;
    u32 first_total = 0;
    u32 count = 1;
    u32 remaining = control;
    for (u32 i = 0; i < n; ++i) {
        const Payment p = batch[i];
        // Every partial total is bounded by the amount spent so far.
        if (p.amount == 0 || p.amount > remaining) return INVALID_COUNT;
        remaining -= p.amount;

        if (p.payee == first) {
            first_total += p.amount;
            continue;
        }

        u32 j = 1;
        while (j < count && out[j].payee != p.payee) ++j;
        if (j == count) {
            out[count++] = (Row){p.payee, p.amount, 0};
        } else {
            out[j].total += p.amount;
        }
    }
    if (remaining != 0) return INVALID_COUNT;
    out[0] = (Row){first, first_total, 0};
    return count;
}

static u32 report(Row *rows, u32 n) {
    for (u32 i = 0; i < n; ++i) {
        if (rows[i].total > rows[i].limit) return 0;
        rows[i].limit -= rows[i].total;
    }
    return 1;
}
