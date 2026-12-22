// Needs the second member, which stands earlier in the archive.
int second(void);
volatile int order;
__attribute__((constructor(150))) static void middle(void) { order = order * 10 + 3; }
int first(void) { return second() + 1; }
