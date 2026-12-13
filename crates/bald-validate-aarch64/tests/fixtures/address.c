extern const unsigned table[2];
extern unsigned delta;
extern unsigned calc(const unsigned *);
unsigned compute(void) { return calc(table) + delta + 12; }
