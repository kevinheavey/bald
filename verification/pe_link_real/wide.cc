// The entry point of console programs that take UTF-16 arguments.
extern "C" {
int wmain(int, wchar_t **, wchar_t **);
int __stand_in_start(int (*)()), __stand_in_argc();
wchar_t **__stand_in_wide_argv();
static int run() { return wmain(__stand_in_argc(), __stand_in_wide_argv(), 0); }
int wmainCRTStartup() { return __stand_in_start(run); }
}
