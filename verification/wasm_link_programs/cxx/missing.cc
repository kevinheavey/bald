// The vtable of a class is where its first virtual function is, and nothing defines that.
struct Missing {
  virtual void absent();
  virtual int answer() { return 1; }
};
extern "C" __attribute__((visibility("default"))) int answer() { return Missing().answer(); }
