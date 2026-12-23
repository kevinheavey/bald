extern int values[];
int plus(int, int);
int own(int x) { return plus(x, 1); }
/* An alias in the object, for a name that is in another library. */
__asm__(".globl _data\n.set _data, _values");
int first(void) { return values[0]; }
