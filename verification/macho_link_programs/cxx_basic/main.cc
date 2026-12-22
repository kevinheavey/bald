#include "shapes.h"
struct Global { const char *n; Global(const char *n) : n(n) { printf("start %s\n", n); } ~Global() { printf("end %s\n", n); } };
static Global first("first");
static Global second("second");
int main() {
    Shape *shapes[] = {new Square(3), new Cube(2)};
    for (Shape *s : shapes) { printf("%s %d\n", s->name(), s->area()); delete s; }
    int a = Counter<int>::next(), b = other_file(), c = Counter<int>::next();
    printf("%d %d %d %d %d\n", a, b, c, Counter<int>::count, inline_variable);
    try { risky(2); } catch (int) { puts("wrong"); } catch (const Error &e) { printf("error %d\n", e.code); }
    try { try { risky(7); } catch (const Error &) { puts("wrong"); } } catch (int n) { printf("int %d\n", n); }
    return 5;
}
