/* Tentative definitions: one real definition, and two that are larger in the
   other file. The last is also more aligned there. With equal sizes, Apple's
   linker did not always use the greater alignment. */
int defined;
char bigger[4];
char aligned[4] __attribute__((aligned(4)));
int only_here;
/* The bits for an alignment of 2 mean something else on a definition. */
short pairs[3];
