
typedef const volatile unsigned long cv_ulong;
enum shade { RED = -7, GREEN = 3, BLUE = 99 };
union number { long integer; double floating; char bytes[8]; };
struct beta;
struct alpha { struct beta *peer; struct alpha *next; int value; };
struct beta { struct alpha *peer; union number value; };
typedef int (*callback)(const char *restrict, unsigned, ...);
struct packet { unsigned a:3; signed b:9; unsigned :2; unsigned c:18;
    cv_ulong *qual; enum shade shade; union number values[3]; callback call;
    struct alpha graph; float real; long double wide; _Bool flag; };
struct packet packet;
struct beta beta;
int variadic(const char *restrict format, unsigned count, ...) { return count; }
int (*function_pointer)(const char *restrict, unsigned, ...) = variadic;
int entry(void) { return packet.a + beta.value.integer; }
