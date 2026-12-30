/* Bounded C interfaces. The host supplies n bytes, a zero suffix and
   fresh state. The budget begins at run, after reactor initialization. */
#include <stdint.h>
#include <stddef.h>
#include <string.h>

uint8_t payload[4096 + 8];

#if defined(CASE_ADLER) || defined(CASE_CRC)
#include "zlib.h"
uint32_t run(uint32_t n) {
#ifdef CASE_ADLER
    return adler32_z(1, payload, n);
#else
    return crc32_z(0, payload, n);
#endif
}
#elif defined(CASE_LENGTH) || defined(CASE_VALID)
#include "utf8.h"
uint32_t run(uint32_t n) {
    const utf8_int8_t *text = (const utf8_int8_t *)payload;
#ifdef CASE_LENGTH
    return utf8nlen(text, n);
#else
    return utf8nvalid(text, n) == NULL;
#endif
}
#elif defined(CASE_REQUEST) || defined(CASE_RESPONSE)
#include "picohttpparser.h"
static struct phr_header headers[128];
uint32_t run(uint32_t n) {
    size_t count = 128;
    int minor;
#ifdef CASE_REQUEST
    const char *method, *path;
    size_t method_len, path_len;
    int used = phr_parse_request((const char *)payload, n, &method, &method_len,
                                 &path, &path_len, &minor, headers, &count, 0);
#else
    const char *message;
    int status;
    size_t length;
    int used = phr_parse_response((const char *)payload, n, &minor, &status,
                                  &message, &length, headers, &count, 0);
#endif
    return used == (int)n ? (uint32_t)count : UINT32_MAX;
}
#elif defined(CASE_JSON_ARRAY)
#include "jsmn.h"
static jsmntok_t tokens[4096];
uint32_t run(uint32_t n) {
    jsmn_parser parser;
    jsmn_init(&parser);
    return jsmn_parse(&parser, (const char *)payload, n, tokens, 4096);
}
#elif defined(CASE_COMPRESS)
#include "lz4.h"
char output[LZ4_COMPRESSBOUND(4096)];
uint32_t run(uint32_t n) {
    return LZ4_compress_default((const char *)payload, output, n, sizeof(output));
}
#elif defined(CASE_FIND)
uint32_t run(uint32_t n) {
    const uint8_t *match = memchr(payload, 255, n);
    return match ? (uint32_t)(match - payload) : n;
}
#elif defined(CASE_BOUNDED)
uint32_t run(uint32_t n) {
    return strnlen((const char *)payload, n);
}
#else
#error "missing operation"
#endif
