#include <stdio.h>
#include <windows.h>
static void show(const char *name) {
    HRSRC r = FindResourceA(NULL, name, (char *)RT_RCDATA);
    printf("%.*s\n", (int)SizeofResource(NULL, r), (char *)LockResource(LoadResource(NULL, r)));
}
int main(void) {
    show(MAKEINTRESOURCEA(7));
    show("NAMED");
    printf("%d\n", FindResourceA(NULL, MAKEINTRESOURCEA(8), (char *)RT_RCDATA) == NULL);
    /* Strings come in blocks of sixteen, each with its length first. */
    HRSRC r = FindResourceA(NULL, MAKEINTRESOURCEA(33 / 16 + 1), (char *)RT_STRING);
    WCHAR *s = LockResource(LoadResource(NULL, r));
    for (int i = 0; i < 33 % 16; i++) s += *s + 1;
    printf("%.*ls\n", *s, s + 1);
    printf("%d\n", FindResourceA(NULL, MAKEINTRESOURCEA(1), (char *)RT_VERSION) != NULL);
    return 0;
}
