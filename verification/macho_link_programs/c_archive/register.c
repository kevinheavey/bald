/* Nothing refers to this member. Only -force_load and -all_load take it. */
extern int registered;
__attribute__((constructor)) static void add(void) { registered++; }
