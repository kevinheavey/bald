/* Bare-metal loader for the trusted ET_EXEC + provider.so test pair.
   Addresses in the executable are absolute. The DSO is copied into
   zeroed, aligned RAM, executable in the simulated machine's boot mode. */
#include "dyn_guest_elf.h"

typedef Word (*Fn)(Word);
typedef struct { Word site, info, addend; } Rela;
enum { W = sizeof(Word), CAP = 4*65536, MODULE = 5 };
#if __riscv
enum { DT_BIAS = 2048, IREL = 58, DESC = 12 };
#else
enum { DT_BIAS = 0, IREL = 12, DESC = 13 };
#endif
enum { ABS = W/4, RELATIVE = 3, COPY = 4, JUMP = 5,
       MOD = W == 4 ? 6 : 7, DTP = MOD+2, TP = MOD+4 };

extern const Byte exe[], dso[];
extern const U32 policy;
extern Word tls_gate(Word);
static Byte image[CAP] __attribute__((aligned(65536)));
static Word area[20] __attribute__((aligned(64)));
static Word report[40];
static Object main_obj, provider;
static const Phdr *segment;
static Word *copy, *ie, *indirect;
static volatile Word *slot;
static volatile Word resolutions;

static Word kind(const Rela *r) { return W == 4 ? r->info & 255 : (U32)r->info; }
static U32 index_of(const Rela *r) { return r->info >> (W == 4 ? 8 : 32); }
static Word address(Word off) { return (Word)image+off; }
static Word invoke(Word code, Word arg) { return ((Fn)code)(arg); }

static int map(Object *o, const Byte *file, Word bias, Word lower) {
    const Ehdr *e = (const Ehdr *)file;
    if (e->type != (bias ? 3 : 2) || e->machine != MACHINE || e->phsize != sizeof(Phdr)
        || e->ident[4] != W/4 || e->ident[5] != (__BYTE_ORDER__ == __ORDER_BIG_ENDIAN__ ? 2 : 1))
        return 0;
    o->mem = (Byte *)bias;
    const Phdr *p = (const Phdr *)(file+e->phoff);
    for (unsigned i = 0; i < e->phnum; ++i, ++p) {
        if (p->type == 1) {
            Word cap = bias ? CAP : CAP+65536;
            if (p->addr < lower || p->addr-lower >= cap ||
                p->memsz > cap-(p->addr-lower) || p->filesz > p->memsz)
                return 0;
            Byte *dst = at(o,p->addr);
            for (Word j = 0; j < p->filesz; ++j) dst[j] = file[p->off+j];
            for (Word j = p->filesz; j < p->memsz; ++j) dst[j] = 0;
        }
        if (p->type == 2) o->dyn = (Dyn *)at(o,p->addr);
        if (p->type == 7 && bias) segment = p;
    }
    return tables(o);
}

static Sym *imported(const Rela *r) {
    U32 i = index_of(r);
    const char *v = needed(&main_obj,main_obj.versions[i] & 32767);
    if (!v) return 0;
    return find_symbol(&provider,main_obj.str+main_obj.sym[i].name,v);
}

static Word resolve(void) {
    const Rela *r = (const Rela *)tag(&main_obj,23);
    Sym *s = imported(r);
    if (!s || (s->info & 15) != 10) return 0;
    ++resolutions;
    Word result = invoke(address(s->value),0);
    if (policy != 2) *slot = result;
    return result;
}

/* The executable's own PLT routes an unbound call here via GOTPLT[0].
   This fixture has exactly one JUMP_SLOT. The argument is in a0. */
static Word lazy(Word arg) { return invoke(resolve(),arg); }

static int relocate(Word block, Word tp) {
    const Rela *p = (const Rela *)tag(&main_obj,7);
    Sym *source = 0;
    for (Word n = tag(&main_obj,8); n; n -= sizeof(Rela), ++p) {
        Sym *s = imported(p);
        if (!s) return 0;
        if (kind(p) == COPY) {
            copy = (Word *)p->site;
            source = s;
        } else if (kind(p) == TP) {
            ie = (Word *)p->site;
            *ie = block+s->value+p->addend-tp;
        } else return 0;
    }
    if (!ie || !copy || !source || source->size != 2*W) return 0;
    /* Object symbol preemption by the main executable's COPY reservation
       applies both to the provider data and to its TLS initializer. */
    p = (const Rela *)at(&provider,tag(&provider,7));
    const Rela *deferred = 0;
    for (Word n = tag(&provider,8); n; n -= sizeof(Rela), ++p) {
        Word *dest = (Word *)at(&provider,p->site);
        Sym *s = provider.sym + index_of(p);
        Word value = s->value+p->addend;
        switch (kind(p)) {
        case RELATIVE: *dest = address(p->addend); break;
        case ABS: *dest = s == source ? (Word)copy+p->addend : address(value); break;
        case MOD: *dest = MODULE; break;
        case DTP: *dest = value-DT_BIAS; break;
        case DESC: dest[0] = (Word)tls_gate; dest[1] = block+value-tp; break;
        case IREL: deferred = p; break;
        default: return 0;
        }
    }
    if (!deferred || !segment || segment->filesz != 2*W || segment->memsz != 4*W) return 0;
    indirect = (Word *)at(&provider,deferred->site);
    *indirect = invoke(address(deferred->addend),0);
    const Byte *src = at(&provider,source->value);
    for (Word i = 0; i < source->size; ++i) ((Byte *)copy)[i] = src[i];
    src = at(&provider,segment->addr);
    for (Word i = 0; i < segment->memsz; ++i)
        ((Byte *)block)[i] = i < segment->filesz ? src[i] : 0;

    p = (const Rela *)tag(&main_obj,23);
    if (tag(&main_obj,2) != sizeof(Rela) || kind(p) != JUMP) return 0;
    slot = (Word *)p->site;
    Word *got = (Word *)tag(&main_obj,3);
    got[0] = (Word)lazy;
    got[1] = (Word)&main_obj;
    if (policy == 1 && !resolve()) return 0;
    return 1;
}

static Word exported(const char *name) { return (Word)lookup(&provider,name,"PARITY"); }

Word *run(void) {
    if (!map(&main_obj,exe,0,EXE_BASE) || !map(&provider,dso,(Word)image,0)
        || !same(main_obj.str+tag(&main_obj,1),provider.str+tag(&provider,14))) return 0;
    Word tp = (Word)area;
    Word *block = area+16;
#ifdef __riscv
    __asm__ volatile ("fence.i\n mv tp,%0" :: "r"(tp) : "memory");
#else
    __asm__ volatile ("ibar 0\n move $tp,%0" :: "r"(tp) : "memory");
#endif
    if (!relocate((Word)block,tp)) return 0;
    Word *pair = (Word *)invoke(exported("dynamic_pair"),0);
    if (pair[0] != MODULE) return 0;
    Word dynamic = (Word)block+pair[1]+DT_BIAS;
    Word desc = invoke(exported("descriptor"),0);
    Word pre = *(Word *)tag(&main_obj,32);
    Word init = *(Word *)at(&provider,tag(&provider,25));
    Word fini = *(Word *)at(&provider,tag(&provider,26));
    Word entry = ((const Ehdr *)exe)->entry;
    Word *item = (Word *)exported("item");
    Word *out = report;
#define EMIT(x) *out++ = (Word)(x)
    EMIT(image); EMIT(tp); EMIT(block); EMIT(tls_gate);
    EMIT(copy); EMIT(copy[0]); EMIT(copy[1]); EMIT(item); EMIT(item[0]);
    for (unsigned i = 0; i < 4; ++i) EMIT(block[i]);
    EMIT(*ie); EMIT(pair); EMIT(pair[0]); EMIT(pair[1]);
    EMIT(dynamic); EMIT(*(Word *)dynamic); EMIT(desc); EMIT(*(Word *)desc);
    EMIT(indirect); EMIT(*indirect); EMIT(pre); EMIT(init); EMIT(fini);
    Word v = invoke(pre,0); EMIT(v);
    v = invoke(init,v); EMIT(v);
    EMIT(slot); EMIT(*slot); EMIT(resolutions);
    v = invoke(entry,v); EMIT(v); EMIT(*slot); EMIT(resolutions);
    v = invoke(entry,v); EMIT(v); EMIT(*slot); EMIT(resolutions);
    EMIT(invoke(fini,v)); EMIT(exported("hook")); EMIT(exported("choose"));
    return out == report+40 ? report : 0;
}
