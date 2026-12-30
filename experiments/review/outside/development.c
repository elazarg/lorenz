#include <stdint.h>
uint8_t payload[4100];

#if DEV == 1
uint32_t run(uint32_t n) {
    unsigned total = 0;
    for (uint32_t i=0; i<n; ++i) total += payload[i];
    return total;
}
#elif DEV == 2
uint32_t run(uint32_t n) {
    uint32_t last = 0;
    for (uint32_t i=0; i<n; ++i)
        if (payload[i]=='X') last = i+1;
    return last;
}
#elif DEV == 3
uint32_t run(uint32_t n) {
    if (n % 3 != 0) return 0;
    uint32_t score = 0;
    for (uint32_t i=0; i<n; i+=3) {
        if (payload[i+2] > 127) return 0;
        score += payload[i] + payload[i+1] + payload[i+2];
    }
    return score;
}
#elif DEV == 4
uint32_t run(uint32_t n) {
    uint32_t i = 0;
    while (i<n && payload[i] >= '0' && payload[i] <= '9') ++i;
    return i;
}
#endif
