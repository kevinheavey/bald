#include <libxml/parser.h>
#include <libxml/xpath.h>
#include <stdio.h>
#include <string.h>
int main(void) {
    const char *text = "<a><b>1</b><b>2</b></a>";
    xmlDocPtr d = xmlReadMemory(text, (int)strlen(text), "a.xml", NULL, 0);
    xmlXPathContextPtr c = xmlXPathNewContext(d);
    xmlXPathObjectPtr o = xmlXPathEvalExpression(BAD_CAST "sum(//b)", c);
    printf("%s %g\n", LIBXML_DOTTED_VERSION, o->floatval);
    int bad = o->floatval != 3;
    xmlXPathFreeObject(o);
    xmlXPathFreeContext(c);
    xmlFreeDoc(d);
    return bad;
}
