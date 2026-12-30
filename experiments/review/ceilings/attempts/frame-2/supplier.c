static u32 decode(const u32 *wire, u32 n, u32 *out)
{
    u32 pos = 0;
    u32 count = 0;

    while (pos < n) {
        const u32 word = wire[pos++];
        if (word == 0) {
            if (pos == n)
                return INVALID_COUNT;

            const u32 tag = wire[pos++];
            if (tag == 1)
                return pos == n ? count : INVALID_COUNT;
            if (tag != 0)
                return INVALID_COUNT;
        }
        out[count++] = word;
    }

    return INVALID_COUNT;  /* Missing end marker. */
}
