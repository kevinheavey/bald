
struct wide_bits { unsigned long long full:64; unsigned tail:1;
 signed long long signed_bits:63; unsigned long long last:1; __int128 wide; };
struct huge { char prefix[8200]; unsigned last:3; long value; };
union huge_union { char large[9000]; long double wide; };
struct wide_bits wide_bits; struct huge huge; union huge_union huge_union;
struct flexible { unsigned count; char bytes[]; }; struct flexible flexible;
struct empty { }; struct empty empty;
struct anonymous { union { int signed_value; unsigned raw; };
 struct { char x; long y; } inner; }; struct anonymous anonymous;
struct zero_width { unsigned first:1; unsigned :0; unsigned second:1; };
struct zero_width zero_width;
_Complex float complex_float; _Complex double complex_double;
_Complex long double complex_long_double; unsigned __int128 unsigned_wide;
