extern const unsigned table[2];
extern unsigned delta;
extern unsigned calc(const unsigned *);
unsigned compute(void) { unsigned n = calc(&table[1]) + delta; delta = n; return n; }
