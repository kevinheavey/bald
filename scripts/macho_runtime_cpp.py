"""Random multi-TU C++ programs for scripts/difftest-macho-runtime.py: weak/inline/template coalescing, vtables, global ctors/dtors, thread_local."""
import random


def gen(seed):
    r = random.Random(seed)
    ntu = r.randint(2, 4)
    nt = r.randint(2, 5)
    h = []
    h.append('extern "C" int printf(const char*, ...);')
    h.append('extern "C" char __dso_handle __asm("___dso_handle");')
    h.append('extern "C" char mh_hdr __asm("__mh_execute_header");')
    h.append('extern unsigned acc_cpp;')
    h.append('inline int shared_iv = %d;' % r.randint(1, 50))
    h.append('inline int lazy_val(int x) { return x * 7 + 1; }')
    h.append('inline int &counter_ref() { static int c = lazy_val(%d); return c; }' % r.randint(1, 9))
    h.append('struct Base { virtual int v(int) = 0; virtual int w(int x) { return x + 1000; } virtual ~Base() {} };')
    for k in range(nt):
        h.append('template<int N> struct T%d : Base { static int counter; int v(int x) override { return x * N + counter++ + %d; } };' % (k, r.randint(0, 99)))
        h.append('template<int N> int T%d<N>::counter = N * %d;' % (k, r.randint(1, 9)))
    h.append('template<class X> inline int tsum(X a, X b) { return (int)(a * 3 + b); }')
    h.append('struct Obj { int id; Obj(int i); ~Obj(); };')
    h.append('int sel(int i);')
    for t in range(ntu):
        h.append('int check%d();' % t)
    files = {'h.hpp': '\n'.join(h) + '\n'}
    for t in range(ntu):
        s = ['#include "h.hpp"']
        if t == 0:
            s.append('unsigned acc_cpp = 3;')
            s.append('Obj::Obj(int i) : id(i) { acc_cpp = acc_cpp * 33u + (unsigned)i; }')
            s.append('Obj::~Obj() { printf("~Obj %d %u\\n", id, acc_cpp); }')
            s.append('int sel(int i) { return i * 2 + 1; }')
        nobj = r.randint(0, 2)
        for j in range(nobj):
            q = r.choice(['static ', '', 'namespace { } static '])
            s.append('%sObj gobj_%d_%d(%d);' % (q, t, j, r.randint(1, 999)))
        if r.random() < 0.5:
            s.append('static int dyninit_%d = lazy_val(%d) + sel(%d);' % (t, r.randint(1, 9), r.randint(1, 9)))
            dyn = 'dyninit_%d' % t
        else:
            dyn = '0'
        tl = r.random() < 0.5
        if tl:
            s.append('static thread_local int tl_%d = lazy_val(%d);' % (t, r.randint(1, 9)))
        s.append('namespace { struct Local : Base { int v(int x) override { return x - %d; } }; }' % t)
        insts = [(r.randrange(nt), r.randint(1, 4)) for _ in range(r.randint(1, 4))]
        s.append('int check%d() {' % t)
        s.append('  int s = 0;')
        s.append('  shared_iv += %d; printf("iv %%d\\n", shared_iv);' % (t + 1))
        s.append('  counter_ref() += %d; printf("cref %%d\\n", counter_ref());' % (t + 2))
        for (k, n) in insts:
            s.append('  { T%d<%d> o; Base *b = &o; s += b->v(%d) + b->w(1); printf("T%d<%d> %%d %%d\\n", T%d<%d>::counter, s); }' % (k, n, r.randint(0, 9), k, n, k, n))
        s.append('  { Base *b = new Local; s += b->v(5); printf("local %d\\n", b->v(5)); delete b; }')
        s.append('  printf("tsum %%d %%d\\n", tsum<int>(%d, 2), tsum<long>(%d, 3));' % (r.randint(0, 9), r.randint(0, 9)))
        if tl:
            s.append('  tl_%d += 2; printf("tl %%d\\n", tl_%d);' % (t, t))
        s.append('  printf("dyn %%d\\n", %s);' % dyn)
        s.append('  return s;')
        s.append('}')
        files['t%d.cpp' % t] = '\n'.join(s) + '\n'
    m = ['#include "h.hpp"', 'int main() {', '  printf("acc %u\\n", acc_cpp);', '  { char *volatile a = &__dso_handle; char *volatile b = &mh_hdr; printf("dso %d %x\\n", a == b, *(unsigned*)b); }']
    for t in range(ntu):
        m.append('  printf("c%d %%d\\n", check%d());' % (t, t))
    m.append('  printf("final iv %d cref %d\\n", shared_iv, counter_ref());')
    m.append('  return (int)(acc_cpp & 0x7f);')
    m.append('}')
    files['tm.cpp'] = '\n'.join(m) + '\n'
    return files
