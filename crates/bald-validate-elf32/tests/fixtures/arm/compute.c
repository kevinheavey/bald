volatile unsigned delta = 7;
const unsigned table[2] = {23,35};
const unsigned *ptr = &table[1];
unsigned compute(void) { unsigned n = *ptr + delta; delta = n; return n; }
