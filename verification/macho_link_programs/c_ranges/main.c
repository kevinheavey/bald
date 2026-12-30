/* Ranges of memory, given by a pointer to the start and one past the end, which C allows. The end belongs to the
   range, even if something else starts there. */
int printf(const char *, ...);

extern const char *const copies[];
const double *two(void);

struct range { const char *start, *end; };
#define RANGE(text) {text, &(text)[sizeof(text)]}
static const struct range ranges[] = {RANGE("one"), RANGE("next"), RANGE("three"), RANGE(""), RANGE("last")};

/* The same from instructions. */
__attribute__((noinline)) static struct range code(int which) {
    if (which == 0) { struct range r = RANGE("in code"); return r; }
    if (which == 1) { struct range r = RANGE("between"); return r; }
    struct range r = RANGE("the end");
    return r;
}

struct numbers { const double *start, *end; };
static const double one = 1.5, other = 2.5;
static const struct numbers numbers[] = {{&one, &one + 1}, {&other, &other + 1}};

static int add(int x) { return x + 1; }
static int sub(int x) { return x - 1; }
int (*volatile functions[])(int) = {add, sub};

static int variables[3] = {1, 2, 3}, more[2] = {4, 5};
int *volatile ends[] = {variables, variables + 3, more, more + 2};

/* The distance of a string from the field itself, as in Swift's descriptors. The object states it from the start of the
   descriptor, so the field holds -8. That is not the string 8 bytes before, which first.c has as well. */
__asm__(".section __TEXT,__cstring,cstring_literals\nl_before: .asciz \"between\"\nl_name: .asciz \"named\"\n"
        ".section __TEXT,__const\n.p2align 2\n.globl _described\n_described: .long 1, 2\n.long l_name - .\n.text");
extern const int described[];

static void walk(struct range r) {
    int left = 20;
    for (const char *p = r.start; p != r.end; p++) {
        if (left-- == 0) { printf("lost\n"); return; }
        printf("%c", *p ? *p : '.');
    }
    printf(" %d\n", (int)(r.end - r.start));
}

int main(void) {
    for (int i = 0; i < 5; i++) walk(ranges[i]);
    for (int i = 0; i < 3; i++) walk(code(i));
    for (int i = 0; i < 2; i++) printf("%d ", (int)(numbers[i].end - numbers[i].start));
    printf("%d %d\n", (int)(ends[1] - ends[0]), (int)(ends[3] - ends[2]));
    printf("%d %d %s %d\n", functions[0](4), functions[1](4), copies[3], (int)*two());
    printf("%s\n", (const char *)&described[2] + described[2]);
    return 0;
}
