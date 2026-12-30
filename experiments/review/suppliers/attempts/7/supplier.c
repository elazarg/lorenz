static u32 group(const Payment *batch, u32 n, u32 control, Row *out) {
    if (n == 0) return control == 0 ? 0 : INVALID_COUNT;

    // Reserve row zero and keep the first payee's total local.
    const u32 first = batch[0].payee;
    u32 first_total = 0;
    u32 count = 1;
    for (u32 i = 0; i < n; ++i) {
        const u32 amount = batch[i].amount;
        if (amount == 0 || amount > control) return INVALID_COUNT;
        control -= amount;

        const u32 payee = batch[i].payee;
        if (payee == first) {
            first_total += amount;
            continue;
        }

        u32 j = 1;
        while (j < count && out[j].payee != payee) ++j;
        if (j == count) {
            out[count++] = (Row){payee, amount, 0};
        } else {
            out[j].total += amount;
        }
    }
    if (control != 0) return INVALID_COUNT;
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
