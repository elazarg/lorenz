The function validates the level and all holds first. It loads and validates
each triple before filtering, then checks holds only for bins below target.
At most one pair is written per triple, so output cannot reach the next
unread triple. Input order and repeats are preserved.

The hold scan costs up to 128 comparisons per eligible bin. Extra space is
constant. The wrapper handles lengths, grants, and publication.

The first draft built unchanged. A local Node.js host checked the Wasm
against a reference using a set of held SKUs. All 41 directed cases and
2,500 seeded random cases passed. Coverage included empty and maximum
sizes, duplicate keys, invalid fields in skipped rows, threshold equality,
late errors, credit and grant limits, acceptance, and refusal.
