/* Both ends of the program are in reach from here. */
int far(int a, double b, const char *name, int (*callback)(int));
int near(int x);

static int twice(int x) { return near(near(x)); }

int middle(int x) { return far(x, 1.0, "middle", twice) + near(x); }
