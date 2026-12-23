#include <stdio.h>

/* Both files and the library define this, and all use one of them. */
__attribute__((weak)) _Thread_local int shared = 5;
/* Both files share this one, but the library has its own. */
__attribute__((weak, visibility("hidden"))) _Thread_local int secret = 21;
_Thread_local int unused[3] = {1, 2, 3};
static _Thread_local long zero;
_Thread_local char byte = 7;
_Thread_local _Alignas(16) long wide[2] = {8, 9};
/* From the archive. */
extern _Thread_local int kept, empty;

int *other_shared(void);
int *other_secret(void);
int library_shared(void);
int library_secret(void);

int main(void) {
    shared++;
    secret++;
    kept++;
    zero += 2;
    printf("%d %d %d\n", shared, &shared == other_shared(), library_shared());
    printf("%d %d %d\n", secret, &secret == other_secret(), library_secret());
    printf("%ld %d %ld %d\n", zero, byte, wide[1], (int)((unsigned long)wide % 16));
    printf("%d %d\n", kept, empty);
    return 0;
}
