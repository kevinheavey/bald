// C that calls a Rust static library and shares its data.
extern const unsigned ANSWER[3];
unsigned long long describe(unsigned);
unsigned fail(unsigned long);
__attribute__((export_name("from_c"))) int from_c(int n) { return describe(n) + ANSWER[1] + fail(0); }
