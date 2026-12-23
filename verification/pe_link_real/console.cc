// The entry point of console programs.
extern "C" {
int main(int, char **, char **);
int __stand_in_start(int (*)()), __stand_in_argc();
char **__stand_in_argv(), **__stand_in_environment();
static int run() { return main(__stand_in_argc(), __stand_in_argv(), __stand_in_environment()); }
int mainCRTStartup() { return __stand_in_start(run); }
}
