const unsigned table[2] = {17,26};
unsigned delta = 16;
const unsigned *ptr = &table[0];
unsigned calc(const unsigned *p) { return *p; }
unsigned other(const unsigned *p) { return *p + 1; }
