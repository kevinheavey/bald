
struct shared { int first; long second; struct shared *next; };
struct shared shared_b;
int shared_two(struct shared *s) { return s->second; }
