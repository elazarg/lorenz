static u32 group(const Payment *batch, u32 n, u32 control, Row *out) {
    // Consume the control without wrapping. Every subset sum then fits a word.
    for (u32 i = 0; i < n; ++i) {
        const u32 amount = batch[i].amount;
        if (!amount || amount > control) return INVALID_COUNT;
        control -= amount;
    }
    if (control) return INVALID_COUNT;

    u32 count = 0;
    for (u32 i = 0; i < n; ++i) {
        const u32 key = batch[i].payee;
        u32 total = 0;
        u32 j = 0;
        for (; j < n; ++j) {
            if (batch[j].payee != key) continue;
            if (j < i) break;  // An earlier occurrence already emitted this row.
            total += batch[j].amount;
        }
        if (j == n) out[count++] = (Row){key, total, 0};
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
