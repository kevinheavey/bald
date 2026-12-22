_Thread_local int counter = 5;
_Thread_local char buffer[100];
int bump(void) { return ++counter; }
