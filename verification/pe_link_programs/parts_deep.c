/* In a second archive, needing the first one again. */
int from_archive(void);
int deep(int n) { return n ? n + deep(n - 1) : from_archive(); }
