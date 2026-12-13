// Minimal console startup for the fixture. The system CRT parses the actual
// command line and runs exit handling. No SDK startup objects are required.
__declspec(dllimport) int __getmainargs(int *, char ***, char ***, int, int *);
__declspec(dllimport) __declspec(noreturn) void exit(int);
extern int main(int, char **);

void mainCRTStartup(void) {
    int argc = 0, mode = 0;
    char **argv = 0, **env = 0;
    if (__getmainargs(&argc, &argv, &env, 0, &mode))
        exit(20);
    exit(main(argc, argv));
}
