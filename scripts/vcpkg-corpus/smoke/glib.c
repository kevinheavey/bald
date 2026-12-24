#include <glib-object.h>
#include <stdio.h>
int main(void) {
    GRegex *r = g_regex_new("b+", 0, 0, NULL);
    char *s = g_regex_replace(r, "abbbc", -1, 0, "-", 0, NULL);
    GObject *o = g_object_new(G_TYPE_OBJECT, NULL);
    printf("%s %s %d\n", s, G_OBJECT_TYPE_NAME(o), g_unichar_isupper(0x391));
    g_object_unref(o);
    g_free(s);
    g_regex_unref(r);
    return 0;
}
