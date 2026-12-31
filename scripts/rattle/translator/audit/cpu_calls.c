/* Instrumentation for the isolated detector only. Count calls even if
   they return the same value. No test setting reaches generated code. */
#include <stdint.h>
#include <stdlib.h>
#include <unistd.h>

extern uint8_t __real_bald_cpu_avx2(void);
extern uint8_t __real_bald_cpu_ssse3(void);
extern uint8_t __real_bald_cpu_avx512f(void);

uint8_t __wrap_bald_cpu_avx2(void) {
    uint8_t answer = __real_bald_cpu_avx2();
    const char *forced = getenv("AUDIT_AVX2");
    if (forced && forced[0]) answer = (uint8_t)(forced[0] - '0');
    if (write(STDERR_FILENO, &answer, 1) != 1) abort();
    return answer;
}

uint8_t __wrap_bald_cpu_ssse3(void) {
    uint8_t answer = __real_bald_cpu_ssse3();
    const char *forced = getenv("AUDIT_SSSE3");
    if (forced && forced[0]) answer = (uint8_t)(forced[0] - '0');
    /* Label the calls so swapping checks cannot pass. */
    uint8_t tag = 0x80 | answer;
    if (write(STDERR_FILENO, &tag, 1) != 1) abort();
    return answer;
}

uint8_t __wrap_bald_cpu_avx512f(void) {
    uint8_t answer = __real_bald_cpu_avx512f();
    const char *forced = getenv("AUDIT_AVX512F");
    if (forced && forced[0]) answer = (uint8_t)(forced[0] - '0');
    uint8_t tag = 0x40 | answer;
    if (write(STDERR_FILENO, &tag, 1) != 1) abort();
    return answer;
}
