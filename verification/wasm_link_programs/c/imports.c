// Names shared with the host: functions, memory and a table of callbacks.
#define NAMED(m, n) __attribute__((import_module(m), import_name(n)))
NAMED("math", "twice") int twice_(int);
NAMED("math", "twice") int twice_again(int);
NAMED("odd module", "odd/nameé") long long odd(long long);
void unlisted(int);
typedef void callback(int);
NAMED("events", "listen") void listen(callback *);

static int seen;
static void heard(int n) { seen += n; }
static void heard_too(int n) { seen += n * 100; }

__attribute__((export_name("start listening"))) void start(void) {
  listen(heard);
  listen(heard_too);
  unlisted(twice_(4) + twice_again(5));
}
__attribute__((export_name("seen"))) int get_seen(void) { return seen; }
__attribute__((export_name("odd"))) long long call_odd(long long n) { return odd(n) + 1; }
// An imported function that also has an address here.
__attribute__((export_name("address"))) int address(void) {
  int (*volatile f)(int) = twice_;
  return f(21);
}
int data_for_host[2] = {11, 22};
__attribute__((export_name("data"))) int *data(void) { return data_for_host; }
