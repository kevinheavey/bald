#define PCRE2_CODE_UNIT_WIDTH 8
#include <pcre2.h>
#include <stdio.h>
#include <string.h>
int main(void) {
    int error;
    PCRE2_SIZE at;
    pcre2_code *re = pcre2_compile((PCRE2_SPTR)"(\\w+)@(\\w+)\\.com", PCRE2_ZERO_TERMINATED, PCRE2_CASELESS, &error, &at, NULL);
    if (!re) return 1;
    int jit = pcre2_jit_compile(re, PCRE2_JIT_COMPLETE);
    const char *text = "to: Some@Example.com";
    pcre2_match_data *m = pcre2_match_data_create_from_pattern(re, NULL);
    int n = pcre2_match(re, (PCRE2_SPTR)text, strlen(text), 0, 0, m, NULL);
    PCRE2_SIZE *v = pcre2_get_ovector_pointer(m);
    printf("%d %d %.*s\n", jit, n, (int)(v[5] - v[4]), text + v[4]);
    return n != 3;
}
