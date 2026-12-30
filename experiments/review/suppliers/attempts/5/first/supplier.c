static u32 group(const Payment *batch, u32 n, u32 control, Row *out) {
    // Once the whole batch fits, every payee's subtotal fits as well.
    for (u32 i = 0; i < n; ++i) {
        const u32 amount = batch[i].amount;
        if (amount == 0 || amount > control) return INVALID_COUNT;
        control -= amount;
    }
    if (control != 0) return INVALID_COUNT;

    u32 grouped[8] = {0};
    u32 count = 0;
    for (u32 i = 0; i < n; ++i) {
        if (grouped[i >> 5] & (1u << (i & 31))) continue;

        const u32 key = batch[i].payee;
        u32 total = 0;
        for (u32 j = i; j < n; ++j) {
            if (batch[j].payee == key) {
                total += batch[j].amount;
                grouped[j >> 5] |= 1u << (j & 31);
            }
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
