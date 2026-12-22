#include <stdio.h>
#include <string.h>
#include "table.h"
int negate(int);
static int zeroed[5000];
static _Alignas(64) int aligned = 11;
static int *middle = &zeroed[2500];
static const char *words[] = {"shared", "shared", "tail-shared", ""};
const double half = 0.5;
int unused_function(int x) { return x + zeroed[0]; }
int main(void) {
    for (int i = 0; i < entry_count; i++)
        printf("%s %d %d\n", entries[i].name, entries[i].apply(i + 3), *entries[i].weight);
    *middle = 9;
    printf("%d %d %d\n", calls, sum(zeroed, 5000), entries[2].apply == negate);
    printf("%d %d %d\n", (int)((unsigned long)&aligned % 64), aligned, (int)(half * 10));
    for (int i = 0; i < 4; i++) printf("[%s]%d", words[i], (int)strlen(words[i]));
    puts("");
    return 3;
}
