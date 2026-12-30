static u32 restock(u32 *bins, u32 rows, const u32 *holds, u32 h, u32 level) {
    if (level > 65535u) return INVALID_COUNT;
    for (u32 i = 0; i < h; ++i) {
        if (holds[i] == 0 || holds[i] > 65535u) return INVALID_COUNT;
    }

    u32 orders = 0;
    for (u32 row = 0; row < rows; ++row) {
        const u32 sku = bins[3 * row];
        const u32 stock = bins[3 * row + 1];
        const u32 reserved = bins[3 * row + 2];
        if (sku == 0 || sku > 65535u || stock > 65535u || reserved > stock)
            return INVALID_COUNT;

        const u32 available = stock - reserved;
        if (available >= level) continue;

        u32 i = 0;
        while (i < h && holds[i] != sku) ++i;
        if (i < h) continue;

        /* The current triple is loaded and orders <= row, so the next triple is safe. */
        bins[2 * orders] = sku;
        bins[2 * orders + 1] = level - available;
        ++orders;
    }
    return orders;
}
