static u32 decode(const u32 *wire, u32 n, u32 *out) {
    if (n < 2 || wire[n - 2] != 0 || wire[n - 1] != 1)
        return INVALID_COUNT;

    const u32 end = n - 2;
    u32 i = 0;
    u32 count = 0;
    while (i < end) {
        const u32 word = wire[i++];
        /* A payload zero must have its own second zero before the end pair. */
        if (word == 0 && (i == end || wire[i++] != 0))
            return INVALID_COUNT;
        out[count++] = word;
    }
    return count;
}
