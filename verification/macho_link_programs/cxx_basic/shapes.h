#include <stdio.h>
struct Shape { virtual ~Shape(); virtual int area() const = 0; virtual const char *name() const { return "shape"; } };
struct Square : Shape { int side; Square(int s) : side(s) {} int area() const override { return side * side; } };
struct Cube : Square { using Square::Square; int area() const override { return 6 * Square::area(); } const char *name() const override; };
/* Both files emit these. The program must have one of each. */
template <class T> struct Counter { static int count; static int next() { static int calls = 100; return ++count + ++calls; } };
template <class T> int Counter<T>::count = 0;
inline int inline_variable = 50;
struct Error { int code; };
struct Fatal : Error { Fatal(int c) : Error{c} {} };
int other_file();
void risky(int);
