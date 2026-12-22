struct entry { const char *name; int (*apply)(int); const int *weight; };
extern const struct entry entries[];
extern const int entry_count;
extern int calls;
int sum(const int *p, int n);
