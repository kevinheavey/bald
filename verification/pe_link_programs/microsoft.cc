// C++ for Microsoft's runtime, without its headers: what the compiler asks of
// the linker and the runtime for objects, exceptions and thread-locals.
typedef unsigned long long usize;
typedef unsigned long ulong;
extern "C" {
__declspec(dllimport) int puts(const char *);
__declspec(dllimport) int putchar(int);
__declspec(dllimport) void *__stdcall CreateThread(void *, usize, ulong(__stdcall *)(void *), void *, ulong, ulong *);
__declspec(dllimport) ulong __stdcall WaitForSingleObject(void *, ulong);
__declspec(dllimport) int __stdcall CloseHandle(void *);
}
void *operator new(usize);
void operator delete(void *, usize) noexcept;

static void show(const char *text, int n) {
  while (*text) putchar(*text++);
  putchar(' ');
  if (n < 0) putchar('-'), n = -n;
  int unit = 1;
  while (n / unit > 9) unit *= 10;
  for (; unit; unit /= 10) putchar('0' + n / unit % 10);
  putchar('\n');
}

// Constructors run before `main` in order, and destructors after it.
struct Loud {
  int id;
  explicit Loud(int id) : id(id) { show("make", id); }
  ~Loud() { show("drop", id); }
};
static Loud first(1), second(2);

struct Shape {
  virtual ~Shape() {}
  virtual int area() const = 0;
};
struct Square : Shape {
  int side;
  explicit Square(int side) : side(side) {}
  int area() const override { return side * side; }
};
struct Named {
  virtual const char *name() const { return "named"; }
};
struct Tile : Square, Named {
  Tile() : Square(5) {}
  const char *name() const override { return "tile"; }
};

struct Error {
  int code;
  Error(int code) : code(code) {}
  Error(const Error &other) : code(other.code + 1) {}
  virtual ~Error() {}
};
struct Worse : Error {
  using Error::Error;
};

template <int N> __declspec(noinline) int fail(int n) {
  Loud local(N);
  if (n == 1) throw Worse(N);
  if (n == 2) throw N;
  if (n == 3) throw "text";
  return n;
}

static int attempt(int n) {
  try {
    return fail<10>(n);
  } catch (const Error &e) {
    return e.code;
  } catch (int i) {
    return -i;
  } catch (...) {
    return 99;
  }
}

static int again(int n) {
  try {
    try {
      return fail<20>(n);
    } catch (Error &e) {
      e.code += 100;
      throw;
    }
  } catch (Worse &w) {
    return w.code;
  }
}

inline Loud &once() {
  static Loud loud(3);
  return loud;
}

static int start() { return 40; }
thread_local int lazy = start();
thread_local int plain = 7;
__declspec(thread) __declspec(align(64)) char wide[64];

static ulong __stdcall work(void *result) {
  lazy += 1;
  plain += 1;
  *(int *)result = lazy * 10 + plain + (int)((usize)wide % 16);
  return 0;
}

extern "C" int main(int argc, char **) {
  show("arguments", argc);
  Shape *shape = new Tile;
  show("area", shape->area());
  if (auto *named = dynamic_cast<Named *>(shape)) puts(named->name());
  delete shape;
  for (int n = 0; n < 4; n++) show("attempt", attempt(n));
  show("again", again(1));
  once().id = 4;
  once();
  int results[2];
  for (int &result : results) {
    void *thread = CreateThread(0, 0, work, &result, 0, 0);
    WaitForSingleObject(thread, -1);
    CloseHandle(thread);
  }
  show("thread", results[0]);
  show("thread", results[1]);
  show("main", lazy * 10 + plain);
  return 5;
}
