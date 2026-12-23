__attribute__((weak)) _Thread_local int shared = 5;
__attribute__((weak, visibility("hidden"))) _Thread_local int secret = 21;

int *other_shared(void) { return &shared; }
int *other_secret(void) { return &secret; }
