#include <stdexcept>
#include <string>
#ifdef BUILDING
#define SHARE __declspec(dllexport)
#elif defined(APART)
#define SHARE __declspec(dllimport)
#else
#define SHARE
#endif
struct SHARE Error : std::runtime_error {
    int code;
    Error(int code);
    ~Error() override;
};
struct SHARE Shape {
    virtual ~Shape();
    virtual int area() const = 0;
    static int alive;
};
SHARE Shape *square(int);
SHARE void fail(int depth);
SHARE int guarded(void (*)());
