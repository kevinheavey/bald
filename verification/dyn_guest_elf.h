/* Native views of trusted Bald fixture files. The standalone and glibc
   observers use the same target-size, target-endian table accessors. */
#pragma once
typedef unsigned char Byte;
typedef unsigned short Half;
typedef unsigned int U32;
typedef unsigned long Word;
typedef struct {
    Byte ident[16];
    Half type, machine;
    U32 version;
    Word entry, phoff, shoff;
    U32 flags;
    Half ehsize, phsize, phnum;
} Ehdr;
typedef struct {
    U32 type;
#if __SIZEOF_LONG__ == 8
    U32 flags;
#endif
    Word off, addr, phys, filesz, memsz;
#if __SIZEOF_LONG__ == 4
    U32 flags;
#endif
    Word align;
} Phdr;
typedef struct {
    U32 name;
#if __SIZEOF_LONG__ == 8
    Byte info, other;
    Half shndx;
    Word value, size;
#else
    Word value, size;
    Byte info, other;
    Half shndx;
#endif
} Sym;
typedef struct { Word tag, value; } Dyn;
typedef struct { Half version, count; U32 file, aux, next; } Need;
typedef struct { U32 hash; Half flags, index; U32 name, next; } Aux;
typedef struct { Half version, flags, index, count; U32 hash, aux, next; } Def;

typedef struct {
    Byte *mem;
    Dyn *dyn;
    const char *str;
    Sym *sym;
    Half *versions;
} Object;

static Byte *at(Object *o, Word address) {
    return (Byte *)((Word)o->mem + address);
}

static Word tag(Object *o, Word key) {
    for (Dyn *d = o->dyn; d->tag; ++d)
        if (d->tag == key) return d->value;
    return 0;
}

static Word offset(Object *o, Word key) {
    Word value = tag(o,key);
#ifdef SYSTEM_LOADER
    /* glibc adjusts selected dynamic pointers in place. */
    if (value >= (Word)o->mem) value -= (Word)o->mem;
#endif
    return value;
}

static int tables(Object *o) {
    if (!o->dyn || tag(o,11) != sizeof(Sym)) return 0;
    o->str = (const char *)at(o,offset(o,5));
    o->sym = (Sym *)at(o,offset(o,6));
    Word versym = offset(o,0x6ffffff0);
    o->versions = versym ? (Half *)at(o,versym) : 0;
    return 1;
}

static int same(const char *x, const char *y) {
    if (!x || !y) return x == y;
    while (*x && *x == *y) { ++x; ++y; }
    return *x == *y;
}

#ifndef SYSTEM_LOADER
static const char *needed(Object *o, Half id) {
    Word pos = tag(o,0x6ffffffe);
    if (id < 2 || !pos) return 0;
    for (;;) {
        Need *n = (Need *)at(o,pos);
        Aux *a = (Aux *)((Byte *)n + n->aux);
        for (Half i = 0; i < n->count; ++i) {
            if ((a->index & 32767) == id) return o->str + a->name;
            a = (Aux *)((Byte *)a + a->next);
        }
        if (!n->next) return 0;
        pos += n->next;
    }
}
#endif

static const char *defined(Object *o, Half id) {
    Word pos = offset(o,0x6ffffffc);
    if (id < 2 || !pos) return 0;
    for (;;) {
        Def *d = (Def *)at(o,pos);
        if (d->index == id) return o->str + *(U32 *)((Byte *)d + d->aux);
        if (!d->next) return 0;
        pos += d->next;
    }
}

/* Avoid a dependency on a compiler-specific division helper on SH-4. */
static U32 bucket(U32 hash, U32 buckets) {
    U32 r = 0;
    for (int i = 0; i < 32; ++i) {
        r = (r << 1) | (hash >> 31);
        if (r >= buckets) r -= buckets;
        hash <<= 1;
    }
    return r;
}

static Sym *find_symbol(Object *o, const char *name, const char *version) {
    Word pos = offset(o,0x6ffffef5);
    int gnu = pos != 0;
    if (!gnu) pos = offset(o,4);
    if (!pos) return 0;
    U32 *tab = (U32 *)at(o,pos);
    U32 *buckets = gnu ? tab + 4 + tab[2]*(sizeof(Word)/4) : tab + 2;
    U32 *chains = buckets + tab[0];
    U32 h = gnu ? 5381 : 0;
    for (const char *p = name; *p; ++p) {
        if (gnu) h = h*33 + *p;
        else {
            h = (h << 4) + *p;
            U32 top = h & 0xf0000000;
            h = (h ^ (top >> 24)) & ~top;
        }
    }
    if (!tab[0]) return 0;
    if (gnu) {
        unsigned bits = sizeof(Word)*8;
        if (!tab[2] || tab[3] >= 32) return 0;
        Word bloom = ((Word *)(tab+4))[(h/bits) & (tab[2]-1)];
        Word mask = ((Word)1 << (h % bits)) | ((Word)1 << ((h >> tab[3]) % bits));
        if ((bloom & mask) != mask) return 0;
    }
    for (U32 i = buckets[bucket(h,tab[0])]; i;) {
        U32 next = chains[gnu ? i-tab[1] : i];
        Sym *s = o->sym + i;
        if (s->shndx && same(name,o->str+s->name) && (!gnu || (h|1) == (next|1))) {
            Half id = o->versions ? o->versions[i] : 0;
            if (version ? same(defined(o,id&32767),version) : !(id&32768))
                return s;
        }
        i = gnu ? ((next&1) ? 0 : i+1) : next;
    }
    return 0;
}

static Word *lookup(Object *o, const char *name, const char *version) {
    Sym *s = find_symbol(o,name,version);
    return s ? (Word *)at(o,s->value) : 0;
}
