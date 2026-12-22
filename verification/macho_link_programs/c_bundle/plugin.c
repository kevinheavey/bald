int host_add(int);
extern int host_value;
__attribute__((visibility("hidden"))) int secret(void) { return host_value; }
int plugin(int x) { return host_add(x) + secret(); }
