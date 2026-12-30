static u32 group(const Payment *batch, u32 n, u32 control, Row *out) {
    u32 grouped[8] = {0};  // One bit per input position, up to 256.
    u32 count = 0;
    for (u32 i = 0; i < n; ++i) {
        if (grouped[i >> 5] & (1u << (i & 31))) continue;

        const u32 key = batch[i].payee;
        u32 total = 0;
        // Earlier groups have different keys. Each amount is charged once,
        // so the original control bounds every partial group sum.
        for (u32 j = i; j < n; ++j) {
            if (batch[j].payee != key) continue;
            const u32 amount = batch[j].amount;
            if (!amount || amount > control) return INVALID_COUNT;
            control -= amount;
            total += amount;
            grouped[j >> 5] |= 1u << (j & 31);
        }
        out[count++] = (Row){key, total, 0};
    }
    return control == 0 ? count : INVALID_COUNT;
}

static u32 report(Row *rows, u32 n) {
    for (u32 i = 0; i < n; ++i) {
        if (rows[i].total > rows[i].limit) return 0;
        rows[i].limit -= rows[i].total;
    }
    return 1;
}
