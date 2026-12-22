int shown(void) { return 1; }
int shown_too(void) { return 2; }
int unlisted(void) { return 3; }
__attribute__((visibility("hidden"))) int hidden(void) { return 4; }
int total(void) { return shown() + shown_too() + unlisted() + hidden(); }
