// Minimal console startup for the fixture. The system CRT parses the actual
// command line and runs exit handling.
#ifdef INITIALIZERS
typedef void (*init_t)(void);
extern init_t __xc_a[], __xc_z[], __xi_a[], __xi_z[];
__declspec(dllimport) void _initterm(init_t *, init_t *);
#endif
__declspec(dllimport) int __getmainargs(int *, char ***, char ***, int, int *);
__declspec(dllimport) __declspec(noreturn) void exit(int);
extern int main(int, char **);

void mainCRTStartup(void) {
    int argc = 0, mode = 0;
    char **argv = 0, **env = 0;
    if (__getmainargs(&argc, &argv, &env, 0, &mode))
        exit(20);
#ifdef INITIALIZERS
    _initterm(__xi_a, __xi_z);
    _initterm(__xc_a, __xc_z);
#endif
    exit(main(argc, argv));
}
