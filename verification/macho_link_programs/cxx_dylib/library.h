#include <stdio.h>
struct Problem { int code; virtual ~Problem(); };
struct Special : Problem { Special(int c) { code = c; } };
inline int &shared_static() { static int value = 1; return value; }
inline int shared_inline = 10;
extern thread_local int library_local;
void fail(int);
void through(void (*)(int));
int library_view();
