
struct clash { long b; double extra; }; enum collision { SAME = 9, ONLY_B = 42 };
struct clash clash_b; enum collision enum_b;
static double local_value;
static double local_function(double value) { return value + local_value; }
double conflict_two(void) { return local_function(clash_b.extra); }
