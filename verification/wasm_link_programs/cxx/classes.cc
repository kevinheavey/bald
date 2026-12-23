// What C++ asks of a linker: one copy of what is inline, constructors in
// order, vtables with thunks, and class identity across files.
#include "classes.h"
#include <coroutine>
#include <cstdlib>

const char *order[16];
volatile int ordered;
static Record late("late");
__attribute__((init_priority(300))) static Record third("300");
__attribute__((init_priority(200))) static Record first("200");
template struct Numbered<1>;
__attribute__((constructor)) static void plain() { Record("function"); }
__attribute__((destructor)) static void last() { puts("destructor"); }

struct Squares {
  struct promise_type {
    int value;
    Squares get_return_object() { return {std::coroutine_handle<promise_type>::from_promise(*this)}; }
    std::suspend_always initial_suspend() { return {}; }
    std::suspend_always final_suspend() noexcept { return {}; }
    std::suspend_always yield_value(int x) { value = x; return {}; }
    void return_void() {}
    void unhandled_exception() { abort(); }
  };
  std::coroutine_handle<promise_type> handle;
};
static Squares squares(int n) {
  for (int i = 1; i <= n; i++) co_yield i * i;
}

int main() {
  for (int i = 0; i < ordered; i++) printf("%s%c", order[i], i + 1 < ordered ? ' ' : '\n');
  Animal *duck = make_duck();
  Flyer *flyer = as_flyer(duck);
  printf("duck %d %d %d\n", duck->count(), flyer->count(), (duck->*counter())());
  printf("one object %d %d\n", flyer->self() == duck, dynamic_cast<void *>(flyer) == dynamic_cast<void *>(duck));
  printf("types %d %d %d\n", typeid(*duck) == duck_type(), dynamic_cast<Swimmer *>(flyer) != nullptr,
         typeid(*duck) == typeid(Animal));
  delete duck;
  printf("one function %d\n", same_function(twice<int>));
  printf("twice %d %d %g\n", twice(10), twice(10), twice(1.5));
  printf("%s %s\n", formatter("n=")(5).c_str(), formatter("m=")(6).c_str());
  int here = per_thread++;
  printf("per thread %d %d %d\n", here, next_per_thread(), per_thread);
  printf("weak %d %d\n", optional_part ? 1 : 0, replaceable());
  auto generator = squares(4);
  for (generator.handle.resume(); !generator.handle.done(); generator.handle.resume())
    printf("%d%c", generator.handle.promise().value, generator.handle.promise().value < 16 ? ' ' : '\n');
  generator.handle.destroy();
}
