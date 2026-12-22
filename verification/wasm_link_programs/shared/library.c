// A side module. It shares functions and data with the main module both ways.
#define EXPORT __attribute__((visibility("default")))
// Volatile, or Clang runs the constructor itself.
EXPORT volatile int library_data = 50;
static int local = 3;
static int *local_pointer = &local;
extern int main_data;
int main_function(int);
static int add(int n) { return n + local; }
EXPORT int (*library_pointer)(int) = add;
EXPORT int library_function(int n) { return main_function(n) + *local_pointer + main_data; }
EXPORT int (*get_function(void))(int) { return library_function; }
__attribute__((constructor)) static void start(void) { library_data++; }
