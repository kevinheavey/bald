int native(int n, int (*f)(int)) { return f(n) + f(n + 1); }
