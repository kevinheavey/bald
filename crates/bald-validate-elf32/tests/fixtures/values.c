const unsigned table[2] = {23,35};
unsigned delta = 7;
const unsigned *ptr = &table[0];
unsigned calc(const unsigned *p) { return *p; }
unsigned other(const unsigned *p) { return *p + 1; }
