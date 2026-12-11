
struct clash { int a; }; enum collision { SAME = -1, ONLY_A = 17 };
struct clash clash_a; enum collision enum_a;
static int local_value;
static int local_function(int value) { return value + local_value; }
int conflict_one(void) { return local_function(clash_a.a); }
