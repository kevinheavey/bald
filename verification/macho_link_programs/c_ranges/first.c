/* Copies of what follows each range in main.c, so that a linker which merges constants moves it away from there. */
const char *const copies[] = {"next", "last", "", "between"};
const double numbers[] = {2.5};
const double *two(void) {
    static const double number = 2.5;
    return &number;
}
