static double slow(int a, int b, int c, int d, int e, int f, int g, int h, double x, float y) { return 0; }
static double fast(int a, int b, int c, int d, int e, int f, int g, int h, double x, float y) {
    return a + b * 2 + c * 3 + d * 4 + e * 5 + f * 6 + g * 7 + h * 8 + x * y;
}
int calls;
static volatile int machine = 2;
/* The linker calls this to find out which function `mix` is. */
__asm__(".symbol_resolver _mix");
void *mix(void) {
    calls++;
    return machine == 2 ? (void *)fast : (void *)slow;
}
