#include <stdio.h>
/* A strong definition beats a weak one. Weak ones are shared with libraries. */
int choice(void) { return 3; }
int fallback(void);
__attribute__((weak)) int both(void) { return 1; }
int library_both(void), stays(void);
/* The library no longer has these when the program runs. */
extern int gone(void) __attribute__((weak_import));
extern int gone_value __attribute__((weak_import));
int main(void) {
    int (*volatile f)(void) = gone;
    int *volatile v = &gone_value;
    printf("%d %d %d\n", choice(), fallback(), both() == library_both());
    printf("%d %d %d\n", f == 0, v == 0, stays());
    return 0;
}
