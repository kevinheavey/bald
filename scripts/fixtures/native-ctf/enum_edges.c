
enum tiny { TINY_ZERO = 0, TINY_MAX = 127 };
enum negative { NEGATIVE_MIN = -128, NEGATIVE_ZERO = 0 };
enum medium { MEDIUM_MAX = 65535 };
enum large { LARGE_MIN = -2147483647 - 1, LARGE_MAX = 2147483647 };
enum unsigned_large { UNSIGNED_MAX = 0xffffffffU };
enum __attribute__((packed)) packed { PACKED_A = 1, PACKED_B = 2 };
struct enum_edges { enum tiny tiny; enum negative negative; enum medium medium;
 enum large large; enum unsigned_large unsigned_large; enum packed packed; };
struct enum_edges enum_edges;
