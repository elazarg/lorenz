static u32 group(const Payment *batch, u32 n, u32 control, Row *out) {
    // Spending down the control bounds every subtotal before we add.
    for (u32 i = 0; i < n; ++i) {
        const u32 amount = batch[i].amount;
        if (amount == 0 || amount > control) return INVALID_COUNT;
        control -= amount;
    }
    if (control != 0) return INVALID_COUNT;

    u32 count = 0;
    for (u32 i = 0; i < n; ++i) {
        const u32 key = batch[i].payee;
        u32 j = 0;
        while (j < i && batch[j].payee != key) ++j;
        if (j < i) continue;

        u32 total = batch[i].amount;
        for (j = i + 1; j < n; ++j) {
            if (batch[j].payee == key) total += batch[j].amount;
        }
        out[count++] = (Row){key, total, 0};
    }
    return count;
}

static u32 report(Row *rows, u32 n) {
    for (u32 i = 0; i < n; ++i) {
        if (rows[i].total > rows[i].limit) return 0;
        rows[i].limit -= rows[i].total;
    }
    return 1;
}
