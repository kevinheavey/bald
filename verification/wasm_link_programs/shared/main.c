#define EXPORT __attribute__((visibility("default")))
extern int library_data;
int library_function(int);
extern int (*library_pointer)(int);
int (*get_function(void))(int);
EXPORT int main_data = 1000;
EXPORT int main_function(int n) { return n * 2; }
int *data_pointer = &library_data;
int (*function_pointer)(int) = library_function;
void print(int);
EXPORT void run(void) {
  print(library_function(4));
  print(library_data);
  print(*data_pointer);
  print(library_pointer(5));
  // One function has one address, whichever module asks.
  print(function_pointer == get_function());
  print(function_pointer(6));
}
