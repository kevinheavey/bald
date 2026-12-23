int add(int x, int y) { return x + y; }
int values[3] = {4, 5, 6};
__attribute__((weak)) int choice(void) { return 1; }
_Thread_local int counter = 5;
int bump(void) { return ++counter; }
int kept_back(void) { return 9; }
