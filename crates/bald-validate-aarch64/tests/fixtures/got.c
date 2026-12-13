extern const unsigned table[2];
extern unsigned delta;
#ifdef ONE_SLOT
unsigned compute(void) { return delta + 35; }
#else
unsigned compute(void) { return table[1] + delta; }
#endif
