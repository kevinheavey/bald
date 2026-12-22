struct Base {
  int n;
  explicit Base(int n) : n(n) {}
  virtual ~Base() = default;
  virtual int value() const { return n; }
};
struct Derived : Base {
  using Base::Base;
  int value() const override { return n * 100; }
};
void throw_from_other_file(int n);
int catch_in_other_file(void (*f)());
