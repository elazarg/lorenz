// Keep one mutable row per payee, in first-appearance order.
static u32 group(const Payment *batch, u32 n, u32 control, Row *out) {
    u32 count = 0;
    for (u32 i = 0; i < n; ++i) {
        const u32 payee = batch[i].payee, amount = batch[i].amount;
        if (!amount || amount > control) return INVALID_COUNT;
        control -= amount;  // The original control bounds every subtotal.
        u32 j = 0;
        while (j < count && out[j].payee != payee) ++j;
        if (j == count) out[count++] = (Row){payee, amount, 0};
        else out[j].total += amount;
    }
    return control ? INVALID_COUNT : count;
}

static u32 report(Row *rows, u32 n) {
    for (u32 i = 0; i < n; ++i) {
        if (rows[i].total > rows[i].limit) return 0;
        rows[i].limit -= rows[i].total;
    }
    return 1;
}
