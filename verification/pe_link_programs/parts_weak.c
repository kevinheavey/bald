/* An archive member that the program pulls in, and its weak spare. */
__attribute__((weak)) int chosen(void) { return -1; }
int from_archive(void) { return chosen() + 1; }
int (*const exported)(void) = from_archive;
