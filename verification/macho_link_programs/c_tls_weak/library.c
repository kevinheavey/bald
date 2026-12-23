__attribute__((weak)) _Thread_local int shared = 100;
__attribute__((weak, visibility("hidden"))) _Thread_local int secret = 200;

int library_shared(void) { return shared; }
int library_secret(void) { return secret; }
