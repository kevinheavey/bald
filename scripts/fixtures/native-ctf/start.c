extern int entry(void); void _start(void) { volatile int result = entry(); (void)result; for (;;) {} }
