#include <expat.h>
#include <stdio.h>
#include <string.h>
static void XMLCALL start(void *n, const XML_Char *name, const XML_Char **a) { printf("%d %s %s\n", (*(int *)n)++, name, a[0] ? a[1] : "-"); }
int main(void) {
    int n = 0;
    const char *text = "<a x='1'><b/><c y='2'>t</c></a>";
    XML_Parser p = XML_ParserCreate(NULL);
    XML_SetUserData(p, &n);
    XML_SetElementHandler(p, start, NULL);
    int ok = XML_Parse(p, text, (int)strlen(text), 1);
    puts(XML_ExpatVersion());
    XML_ParserFree(p);
    return !ok || n != 3;
}
