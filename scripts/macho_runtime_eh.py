"""Random multi-TU C++ programs that throw, for scripts/difftest-macho-runtime.py.

Functions of many frame shapes (saved registers, large and dynamic stacks,
doubles) call one another with guards, handlers, rethrows and inline
functions whose LSDAs coalesce, and print what runs and in which order.
"""
import random

HEADER = '''extern "C" int printf(const char *, ...);
extern "C" void *memset(void *, int, unsigned long);
struct E0 { int v; E0(int v) : v(v) {} };
struct E1 : E0 { E1(int v) : E0(v + 1) {} };
struct E2 { long a, b; };
struct Guard { int id; Guard(int id) : id(id) {} ~Guard(); };
inline void raise(int x) {
  switch (x & 3) {
  case 0: throw E0(x);
  case 1: throw E1(x);
  case 2: throw x;
  default: throw E2{x, x + 1};
  }
}
__attribute__((noinline)) void use(void *);
extern volatile int zero;
'''


def body(r, name, callees, prefix=''):
    """One function of `int name(int x)`, calling only `callees`."""
    def call(arg):
        kind = r.random()
        if callees and kind < 0.75:
            return '%s(%s)' % (r.choice(callees), arg)
        if kind < 0.9:
            return '(((%s) %% %d == 0) ? (raise(%s), 0) : (%s))' % (arg, r.randint(2, 4), arg, arg)
        return '(%s)' % arg
    s = ['%sint %s(int x) {' % (prefix, name), '  int r = x;']
    shape = r.randint(0, 6)
    n = r.randint(1, 12)
    if shape == 1:
        s.append('  char big[%d]; memset(big, x, sizeof big); use(big); r += big[3];' % r.choice([40, 300, 5000, 40000]))
    elif shape == 2:
        s.append('  char *dyn = (char *)__builtin_alloca(%d + (x & 63)); dyn[0] = 1; use(dyn); r += dyn[0];' % r.choice([16, 700]))
    elif shape == 3:
        s.append('  double d0 = x * 0.5, d1 = x + 3.0, d2 = d0 * d1;')
    elif shape == 4:
        s.append('  alignas(%d) char al[64]; al[1] = 2; use(al); r += al[1];' % r.choice([32, 64, 256]))
    for i in range(n):
        s.append('  int v%d = x * %d + zero;' % (i, r.randint(2, 99)))
    for _ in range(r.randint(1, 3)):
        kind = r.randint(0, 4)
        a = 'x + %d' % r.randint(0, 5)
        if kind == 0:
            s.append('  { Guard g(%d); r += %s; }' % (r.randint(0, 999), call(a)))
        elif kind in (1, 2):
            s.append('  try { %sr += %s; }' % ('Guard g(%d); ' % r.randint(0, 999) if r.random() < 0.5 else '', call(a)))
            for h in r.sample(['E0 &e', 'E1 &e', 'int e', 'E2 &e'], r.randint(1, 3)):
                value = {'E0 &e': 'e.v', 'E1 &e': 'e.v', 'int e': 'e', 'E2 &e': '(int)e.a'}[h]
                tail = ' throw;' if r.random() < 0.2 else ' raise(r);' if r.random() < 0.1 else ''
                s.append('  catch (%s) { printf("%s %s %%d\\n", %s); r += %d;%s }' % (h, name.split('<')[0], h[:2], value, r.randint(1, 9), tail))
            if r.random() < 0.3:
                s.append('  catch (...) { printf("%s all\\n"); r ^= 5;%s }' % (name.split('<')[0], ' throw;' if r.random() < 0.3 else ''))
        else:
            s.append('  r += %s;' % call(a))
    s.append('  r += %s;' % ' + '.join('v%d' % i for i in range(n)))
    if shape == 3:
        s.append('  r += (int)(d0 + d1 * d2);')
    s += ['  return r & 0xffff;', '}']
    return '\n'.join(s)


def gen(seed):
    r = random.Random(seed)
    ntu = r.randint(2, 5)
    header, names = [HEADER], []
    # Inline and template functions: every TU has a copy, with its LSDA.
    for i in range(r.randint(2, 6)):
        name = 'inl%d' % i
        template = r.random() < 0.4
        header.append(body(r, name, list(names), 'template <int N> ' if template else r.choice(['inline ', 'inline __attribute__((noinline)) '])))
        names.append(name + '<%d>' % r.randint(1, 3) if template else name)
    parts = {t: ['#include "h.hpp"'] for t in range(ntu)}
    parts[0].append('Guard::~Guard() { printf("~%d\\n", id); }\nvolatile int zero;\nvoid use(void *) {}')
    for i in range(r.randint(ntu, 5 * ntu)):
        t = r.randrange(ntu)
        name = 'fn%d' % i
        kind = r.choice(['', '', '__attribute__((noinline)) ', '__attribute__((visibility("hidden"))) ',
                         '__attribute__((weak)) ', '__attribute__((cold)) '])
        text = body(r, name, list(names), kind)
        parts[t].append(text)
        if r.random() < 0.25:   # an identical function, for ICF
            parts[r.randrange(ntu)].append(text.replace('int %s(' % name, 'int %s_twin(' % name, 1))
            header.append('int %s_twin(int);' % name)
            names.append(name + '_twin')
        header.append('int %s(int);' % name)
        names.append(name)
    main = ['#include "h.hpp"', 'int main() {']
    for name in r.sample(names, min(len(names), 12)):
        for x in (r.randint(0, 9), r.randint(10, 40)):
            main.append('  try { printf("%s %%d\\n", %s(%d)); } catch (E0 &e) { printf("main E0 %%d\\n", e.v); }'
                        ' catch (...) { printf("main all\\n"); }' % (name, name, x))
    main += ['  return 0;', '}']
    files = {'t%d.cpp' % t: '\n'.join(lines) + '\n' for t, lines in parts.items()}
    files['h.hpp'] = '#pragma once\n' + '\n'.join(header) + '\n'
    files['tm.cpp'] = '\n'.join(main) + '\n'
    return files
