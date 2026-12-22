extern int shared_value;
int inner(int);
int outer(int x) { shared_value++; return inner(x) * 2; }
