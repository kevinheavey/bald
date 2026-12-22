#ifdef BUILDING
#define SHARE __declspec(dllexport)
#elif defined(PLAIN)
#define SHARE
#else
#define SHARE __declspec(dllimport)
#endif
struct pair { int a, b; };
SHARE extern int counter;
SHARE extern struct pair pairs[3];
SHARE extern const char *const title;
SHARE int bump(int);
SHARE int apply(int (*)(int), int);
SHARE void *address_of_counter(void);
