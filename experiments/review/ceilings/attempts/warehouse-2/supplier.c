static u32 restock(u32 *bins, u32 rows, const u32 *holds, u32 h, u32 level)
{
    if (level > 65535u)
        return INVALID_COUNT;
    for (u32 j = 0; j < h; ++j) {
        if (holds[j] == 0 || holds[j] > 65535u)
            return INVALID_COUNT;
    }

    u32 orders = 0;
    for (u32 i = 0; i < rows; ++i) {
        const u32 sku = bins[3 * i];
        const u32 on_hand = bins[3 * i + 1];
        const u32 reserved = bins[3 * i + 2];
        if (sku == 0 || sku > 65535u || on_hand > 65535u || reserved > on_hand)
            return INVALID_COUNT;

        const u32 available = on_hand - reserved;
        if (available >= level)
            continue;

        u32 j = 0;
        while (j < h && holds[j] != sku)
            ++j;
        if (j < h)
            continue;

        /* With orders <= i, both writes precede the next unread triple. */
        bins[2 * orders] = sku;
        bins[2 * orders + 1] = level - available;
        ++orders;
    }
    return orders;
}
