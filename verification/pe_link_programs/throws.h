/* Templates and inline functions that throw, in both files of the program.
 * One copy stays, with its unwind record and exception table. */
#include <cstdio>
#include <exception>
#include <stdexcept>
#include <string>
struct Note {
    const char *text;
    Note(const char *text) : text(text) {}
    ~Note() { std::printf("leave %s\n", text); }
};
template <int N> struct Tagged : std::logic_error {
    Tagged() : std::logic_error("tag " + std::to_string(N)) {}
};
template <int N> int throwing(int depth) {
    Note note(N == 1 ? "one" : "two");
    if (depth == 0) throw Tagged<N>();
    return throwing<N>(depth - 1) + 1;
}
inline int translate(int (*f)(int), int depth) {
    try {
        return f(depth);
    } catch (Tagged<1> &) {
        std::throw_with_nested(std::runtime_error("outer"));
    }
}
int elsewhere(int);
void *address();
