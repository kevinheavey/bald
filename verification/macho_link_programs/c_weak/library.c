__attribute__((weak)) int both(void) { return 1; }
int library_both(void) { return both(); }
#ifndef REMOVED
int gone(void) { return 5; }
int gone_value = 6;
#endif
int stays(void) { return 7; }
