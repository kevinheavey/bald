
struct shared { int first; long second; struct shared *next; };
struct shared shared_a;
int shared_one(struct shared *s) { return s->first; }
