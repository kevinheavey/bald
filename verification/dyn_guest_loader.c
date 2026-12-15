/* Observer for the four known Bald diamond files only. Native ELF
   structures and pointers use the guest word size and endianness.
   SYSTEM_LOADER reads glibc's link_map after startup relocation.
   The standalone variant maps and relocates embedded files itself. */
#include "dyn_guest_elf.h"

enum { N = 4, PAGE = 65536, CAP = 4*PAGE };
#ifndef SYSTEM_LOADER
extern const Byte file0[], file1[], file2[], file3[];
static Byte images[N][CAP] __attribute__((aligned(PAGE)));
#endif
static Word report[20];

#ifndef SYSTEM_LOADER
static int attach(Object *o, Byte *mem, const Byte *file) {
    const Ehdr *e = (const Ehdr *)file;
    if (e->ident[0] != 127 || e->ident[1] != 'E' || e->ident[2] != 'L' || e->ident[3] != 'F'
        || e->type != 3 || e->machine != MACHINE || e->phsize != sizeof(Phdr)
        || e->ident[4] != sizeof(Word)/4
        || e->ident[5] != (__BYTE_ORDER__ == __ORDER_BIG_ENDIAN__ ? 2 : 1))
        return 0;
    o->mem = mem;
    o->dyn = 0;
    const Phdr *p = (const Phdr *)(file + e->phoff);
    for (unsigned i = 0; i < e->phnum; ++i, ++p) {
        if (p->addr >= CAP || p->memsz > CAP-p->addr || p->filesz > p->memsz) return 0;
        if (p->type == 1)
            for (Word j = 0; j < p->filesz; ++j) mem[p->addr+j] = file[p->off+j];
        if (p->type == 2) o->dyn = (Dyn *)(mem + p->addr);
    }
    return tables(o);
}
#endif

#ifndef SYSTEM_LOADER
static int bind(Object *o, Object **scope) {
    int rela = tag(o,7) != 0;
    Word size = tag(o,rela ? 8 : 18);
    Word *p = (Word *)(o->mem + tag(o,rela ? 7 : 17));
    unsigned stride = rela ? 3 : 2;
    while (size) {
        if (size < stride*sizeof(Word)) return 0;
        U32 index = p[1] >> (sizeof(Word) == 4 ? 8 : 32);
        U32 kind = sizeof(Word) == 4 ? (p[1]&255) : (U32)p[1];
        if (kind != ABSOLUTE || !index) return 0;
        Word *target = (Word *)(o->mem + p[0]);
        Word addend = rela ? p[2] : *target;
        Half id = o->versions ? o->versions[index]&32767 : 0;
        const char *v = needed(o,id);
        if (id > 1 && !v) return 0;
        Word *provider = 0;
        for (int i = 0; i < N && !provider; ++i)
            provider = lookup(scope[i],o->str+o->sym[index].name,v);
        if (!provider) return 0;
        *target = (Word)provider + addend;
        p += stride;
        size -= stride*sizeof(Word);
    }
    return 1;
}
#endif

static Word *observe(Object *o, Word *dst, const char *name, const char *v, int count) {
    Word *p = lookup(o,name,v);
    if (!p || !dst) return 0;
    *dst++ = (Word)p;
    while (count--) *dst++ = *p++;
    return dst;
}

#ifdef SYSTEM_LOADER
typedef struct Map {
    Word bias;
    const char *name;
    Dyn *dyn;
    struct Map *next;
} Map;
typedef struct { int version; Map *head; } Debug;
extern Dyn _DYNAMIC[] __attribute__((visibility("hidden")));

static int loaded(Object *os) {
    Debug *debug = 0;
    for (Dyn *d = _DYNAMIC; d->tag; ++d)
        if (d->tag == 21) debug = (Debug *)d->value;
    if (!debug) return 0;
    unsigned seen = 0;
    for (Map *map = debug->head; map; map = map->next) {
        const char *name = map->name;
        if (!name) continue;
        for (const char *p = name; *p; ++p)
            if (*p == '/') name = p+1;
        int i;
        if (same(name,"ab.so") || same(name,"ba.so")) i = 0;
        else if (same(name,"a.so")) i = 1;
        else if (same(name,"b.so")) i = 2;
        else if (same(name,"leaf.so")) i = 3;
        else continue;
        if (seen & (1u << i)) return 0;
        seen |= 1u << i;
        os[i].mem = (Byte *)map->bias;
        os[i].dyn = map->dyn;
        if (!tables(os+i)) return 0;
    }
    return seen == (1u << N)-1;
}
#endif

Word *run(void) {
    Object os[N];
#ifdef SYSTEM_LOADER
    if (!loaded(os)) return 0;
#else
    Object *scope[N];
    if (!attach(os,images[0],file0) || !attach(os+1,images[1],file1)
        || !attach(os+2,images[2],file2) || !attach(os+3,images[3],file3)) return 0;
    scope[0] = os;
    int count = 1;
    for (int i = 0; i < count; ++i) {
        Object *o = scope[i];
        for (Dyn *d = o->dyn; d->tag; ++d) {
            if (d->tag != 1) continue;
            Object *next = 0;
            for (int j = 0; j < N; ++j)
                if (same(o->str+d->value,os[j].str+tag(os+j,14))) next = os+j;
            if (!next) return 0;
            int k = 0;
            while (k < count && scope[k] != next) ++k;
            if (k == count) scope[count++] = next;
        }
    }
    if (count != N) return 0;
    for (int i = N; i; --i) if (!bind(scope[i-1],scope)) return 0;
#endif
    for (int i = 0; i < N; ++i) report[i] = (Word)os[i].mem;
    Word *p = observe(os,report+N,"slots",0,3);
    for (int i = 1; i < 3; ++i) {
        p = observe(os+i,p,"item","V1",1);
        p = observe(os+i,p,"item",0,2);
    }
    p = observe(os+3,p,"leaf",0,1);
    return p == report+20 ? report : 0;
}
