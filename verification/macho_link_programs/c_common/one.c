/* Tentative definitions: one real definition, one larger, one more aligned. */
int defined;
char bigger[4];
char aligned[8] __attribute__((aligned(4)));
int only_here;
