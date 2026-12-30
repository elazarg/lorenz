static u32 group(const Payment *batch, u32 n, u32 control, Row *out) {
    u32 count = 0;
    u32 left = control;
    for (u32 i = 0; i < n; ++i) {
        const Payment p = batch[i];
        // Each subtotal is bounded by the amount deducted from control.
        if (p.amount == 0 || p.amount > left) return INVALID_COUNT;
        left -= p.amount;

        u32 j = 0;
        while (j < count && out[j].payee != p.payee) ++j;
        if (j == count) {
            out[count++] = (Row){p.payee, p.amount, 0};
        } else {
            out[j].total += p.amount;
        }
    }
    return left == 0 ? count : INVALID_COUNT;
}

static u32 report(Row *rows, u32 n) {
    for (u32 i = 0; i < n; ++i) {
        if (rows[i].total > rows[i].limit) return 0;
        rows[i].limit -= rows[i].total;
    }
    return 1;
}
