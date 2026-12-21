"""Random multi-TU C programs for scripts/difftest-macho-runtime.py.

Each program prints what it computes: data and function pointers, strings,
weak and common symbols, TLVs, constructors. Running bald's and ld64.lld's
links must print the same.

    python3 scripts/macho_runtime_c.py SEED OUTDIR [OPTIONS_JSON]
"""
import random, sys, os, json

LITS = ["alpha", "beta", "gamma", "alphabet", "bet", "hello world", "world", "", "x", "delta%d",
        "the quick brown fox", "fox", "quick", "zeta", "eta", "a\\tb", "longer string literal number one",
        "number one"]


class Gen:
    def __init__(self, seed, opts):
        self.r = random.Random(seed)
        self.opts = opts
        r = self.r
        self.ntu = r.randint(2, 4) if not opts.get('big') else r.randint(12, 30)
        self.big = 3 if opts.get('big') else 1
        self.tus = [dict(decls=[], defs=[], funcs=[], checks=[], ctors=[]) for _ in range(self.ntu)]
        self.globals = []   # (name, tu, kind, info)
        self.funcs = []     # (name, tu, level)
        self.weakvars = []
        self.uid = 0

    def name(self, p):
        self.uid += 1
        return '%s%d' % (p, self.uid)

    def lit(self):
        return '"%s"' % self.r.choice(LITS)

    def gen(self):
        r = self.r
        # common header for every TU
        hdr = ['int printf(const char*, ...);', 'int puts(const char*);', 'void *memcpy(void*, const void*, unsigned long);',
               'void *memset(void*, int, unsigned long);', 'unsigned long strlen(const char*);', 'int strcmp(const char*, const char*);',
               'void *malloc(unsigned long);', 'void free(void*);', 'extern int ext_data_arr[];',
               'struct Big { int a[%d]; };' % r.choice([8, 40, 200]),
               'struct S { int a; const char *s; int (*f)(int); int *p; long l; };',
               'extern unsigned acc;']
        self.hdr = hdr
        # --- data arrays
        for t in range(self.ntu):
            for _ in range(r.randint(1, 4) * self.big):
                n = r.randint(1, 40)
                nm = self.name('arr')
                vals = [r.randint(-1000, 1000) for _ in range(n)]
                kind = r.choice(['global', 'global', 'static', 'const', 'hidden', 'bss', 'aligned', 'section', 'constglobal'])
                init = '{%s}' % ','.join(map(str, vals))
                if kind == 'bss':
                    vals = [0] * n
                    d = 'int %s[%d];' % (nm, n)
                elif kind == 'static':
                    d = 'static int %s[%d] = %s;' % (nm, n, init)
                elif kind == 'const':
                    d = 'static const int %s[%d] = %s;' % (nm, n, init)
                elif kind == 'constglobal':
                    d = 'const int %s[%d] = %s;' % (nm, n, init)
                elif kind == 'hidden':
                    d = '__attribute__((visibility("hidden"))) int %s[%d] = %s;' % (nm, n, init)
                elif kind == 'aligned':
                    d = '__attribute__((aligned(%d))) int %s[%d] = %s;' % (r.choice([16, 64, 256, 4096]), nm, n, init)
                else:
                    if kind == 'section':
                        sect = '__mysect%d' % r.randint(0, 1)
                        d = '__attribute__((section("__DATA,%s"))) int %s[%d] = %s;' % (sect, nm, n, init)
                    else:
                        d = 'int %s[%d] = %s;' % (nm, n, init)
                self.tus[t]['defs'].append(d)
                cq = 'const ' if kind in ('const', 'constglobal') else ''
                self.globals.append(dict(name=nm, tu=t, kind=kind, n=n, vals=vals, sect=sect if kind == 'section' else None, ext='extern %sint %s[%d];' % (cq, nm, n),
                                         local=kind in ('static', 'const')))
        # --- common / tentative
        self.commons = []
        if self.opts.get('fcommon'):
            for _ in range(r.randint(0, 3)):
                nm = self.name('cmn')
                tus = r.sample(range(self.ntu), r.randint(1, self.ntu))
                init_tu = r.choice(tus + [None, None])
                for t in tus:
                    if t == init_tu:
                        self.tus[t]['defs'].append('int %s = %d;' % (nm, r.randint(1, 99)))
                    else:
                        self.tus[t]['defs'].append('int %s;' % nm)
                self.commons.append((nm, tus))
                for t in range(self.ntu):
                    if t not in tus:
                        self.tus[t]['decls'].append('extern int %s;' % nm)
        # --- weak vars
        for _ in range(r.randint(0, 3)):
            nm = self.name('wv')
            tus = r.sample(range(self.ntu), r.randint(1, self.ntu))
            strong = r.choice(tus + [None])
            for t in tus:
                if t == strong:
                    self.tus[t]['defs'].append('int %s = %d;' % (nm, 1000 + t))
                else:
                    self.tus[t]['defs'].append('__attribute__((weak)) int %s = %d;' % (nm, 100 + t))
            for t in range(self.ntu):
                if t not in tus:
                    self.tus[t]['decls'].append('extern int %s;' % nm)
            self.weakvars.append(nm)
        # --- functions: level ordering avoids recursion
        level = 0
        for t in range(self.ntu):
            # per-TU static helper with shared name
            self.tus[t]['funcs'].append('static int helper(int x) { return x * %d + %d; }' % (r.randint(2, 9), t))
            self.tus[t]['funcs'].append('static int sl(void) { static int cnt = %d; return cnt++; }' % (t * 10))
        allfn = []
        for t in range(self.ntu):
            for _ in range(r.randint(2, 5) * self.big):
                allfn.append((self.name('fn'), t))
        r.shuffle(allfn)
        for idx, (nm, t) in enumerate(allfn):
            kind = r.choice(['global', 'global', 'static', 'weak', 'hidden', 'noinline'])
            if kind == 'static':
                # static functions cannot be called from other TUs; keep callees within same TU
                pass
            body = self.func_body(nm, t, allfn[:idx], kind)
            self.funcs.append(dict(name=nm, tu=t, kind=kind))
            self.tus[t]['funcs'].append(body)
        # weak function collisions
        for _ in range(r.randint(0, 2)):
            nm = self.name('wf')
            tus = r.sample(range(self.ntu), r.randint(1, self.ntu))
            strong = r.choice(tus + [None])
            for t in tus:
                attr = '' if t == strong else '__attribute__((weak)) '
                self.tus[t]['funcs'].append('%sint %s(int x) { return x + %d; }' % (attr, nm, (2000 if t == strong else 200) + t))
            for t in range(self.ntu):
                if t not in tus:
                    self.tus[t]['decls'].append('int %s(int);' % nm)
            self.funcs.append(dict(name=nm, tu=tus[0], kind='weakcoll'))
            self.tus[0]['checks'].append('printf("wf %%d\\n", %s(5));' % nm)
        # --- ICF twins
        if r.random() < 0.6:
            body = 'return x * %d + %d;' % (r.randint(2, 9), r.randint(0, 9))
            tw = []
            for i in range(r.randint(2, 3)):
                t = r.randrange(self.ntu)
                nm = self.name('twin')
                st = r.random() < 0.3
                self.tus[t]['funcs'].append('%s__attribute__((noinline)) int %s(int x) { %s }' % ('static ' if st else '', nm, body))
                self.funcs.append(dict(name=nm, tu=t, kind='static' if st else 'global'))
                tw.append((nm, t, st))
            for (a, ta, sa) in tw:
                for (b, tb, sb) in tw:
                    if a < b and (ta == tb or not (sa or sb)):
                        tt = ta if sa else (tb if sb else r.choice([ta, tb]))
                        self.tus[tt]['checks'].append('{ int (*volatile p1)(int) = %s; int (*volatile p2)(int) = %s; printf("twin %%d %%d\\n", p1 == p2, p1(2) + p2(3)); }' % (a, b))
        # --- pointer data
        for t in range(self.ntu):
            for _ in range(r.randint(1, 5) * self.big):
                self.ptr_data(t)
        # --- TLS
        if self.opts.get('tls', True):
            for t in range(self.ntu):
                for _ in range(r.randint(0, 2)):
                    self.tls(t)
        # --- constructors
        for t in range(self.ntu):
            for _ in range(r.randint(0, 2)):
                nm = self.name('ctor')
                k = r.randint(1, 1000)
                self.tus[t]['funcs'].append('__attribute__((constructor)) static void %s(void) { acc = acc * 31u + %du; }' % (nm, k))
            if r.random() < 0.3:
                nm = self.name('dtor')
                self.tus[t]['funcs'].append('__attribute__((destructor)) static void %s(void) { printf("dtor %%u\\n", acc + %d); }' % (nm, t))
        # extras
        for t in range(self.ntu):
            for _ in range(r.randint(0, 2)):
                self.extra(t)
        # checks: each TU gets check function
        out = {}
        for t in range(self.ntu):
            tu = self.tus[t]
            src = list(hdr)
            # declare externs of all non-local globals of other TUs
            for g in self.globals:
                if g['tu'] != t and not g['local']:
                    src.append(g['ext'])
            for f in self.funcs:
                if f['tu'] != t and f['kind'] not in ('static', 'weakcoll'):
                    src.append('int %s(int);' % f['name'])
            for t2 in range(self.ntu):
                src.append('void check%d(void);' % t2)
            src.append('static int helper(int);')
            src.append('static int sl(void);')
            for f in self.funcs:
                if f['tu'] == t and f['kind'] == 'static':
                    src.append('static int %s(int);' % f['name'])
                elif f['tu'] == t and f['kind'] != 'weakcoll':
                    src.append('int %s(int);' % f['name'])
            src += tu['decls']
            if t == 0:
                src.append('unsigned acc = 7;')
            src += tu['defs']
            src += tu['funcs']
            src.append('void check%d(void) {' % t)
            src += ['  ' + c for c in tu['checks']]
            src.append('  printf("helper%d %%d %%d sl %%d %%d\\n", helper(3), helper(-2), sl(), sl());' % t)
            for g in self.globals:
                if g['tu'] == t:
                    i = r.randrange(g['n'])
                    src.append('  printf("%s[%d]=%%d\\n", %s[%d]);' % (g['name'], i, g['name'], i))
            for f in self.funcs:
                if f['tu'] == t and f['kind'] != 'weakcoll':
                    a = r.randint(-50, 50)
                    src.append('  printf("%s(%d)=%%d\\n", %s(%d));' % (f['name'], a, f['name'], a))
            src.append('}')
            out['t%d.c' % t] = '\n'.join(src) + '\n'
        m = list(hdr)
        for t2 in range(self.ntu):
            m.append('void check%d(void);' % t2)
        wdef = set()
        for nm in self.weakvars:
            if self.r.random() < 0.3:
                m.append('__attribute__((weak)) int %s = 555;' % nm); wdef.add(nm)
            else:
                m.append('extern int %s;' % nm)
        for nm, _ in self.commons:
            m.append('extern int %s;' % nm)
        for nm in getattr(self, 'tlsglobals', []):
            m.append('extern __thread int %s;' % nm)
        m.append('int main(void) {')
        for nm in getattr(self, 'tlsglobals', []):
            m.append('  %s += 100; printf("main %s %%d\\n", %s);' % (nm, nm, nm))
        m.append('  printf("acc %u\\n", acc);')
        for nm in self.weakvars:
            m.append('  printf("%s %%d\\n", %s);' % (nm, nm))
        for nm, _ in self.commons:
            m.append('  %s += 3; printf("%s %%d\\n", %s);' % (nm, nm, nm))
        for t2 in range(self.ntu):
            m.append('  check%d();' % t2)
        m.append('  return (int)(acc & 0x7f);')
        m.append('}')
        out['tm.c'] = '\n'.join(m) + '\n'
        return out

    def expr(self, t, callees, depth=0):
        r = self.r
        c = r.randint(0, 9)
        if depth > 2 or c == 0:
            return r.choice(['x', str(r.randint(-20, 20)), 'helper(x)', 'sl()'])
        if c in (1, 2):
            op = r.choice(['+', '-', '*', '^', '&', '|'])
            return '(%s %s %s)' % (self.expr(t, callees, depth + 1), op, self.expr(t, callees, depth + 1))
        if c in (3, 4):
            gs = [g for g in self.globals if g['tu'] == t or not g['local']]
            if gs:
                g = r.choice(gs)
                return '%s[(unsigned)(%s) %% %du]' % (g['name'], self.expr(t, callees, depth + 1), g['n'])
        if c in (5, 6) and callees:
            f = r.choice(callees)
            return '%s(%s)' % (f, self.expr(t, callees, depth + 1))
        if c == 7:
            return '(%s ? %s : %s)' % (self.expr(t, callees, depth + 1), self.expr(t, callees, depth + 1), self.expr(t, callees, depth + 1))
        return 'x'

    def func_body(self, nm, t, prev, kind):
        r = self.r
        # callable: global funcs from any TU (non-static) or static from same TU
        callees = []
        for (fn, ft) in prev:
            fk = next(f['kind'] for f in self.funcs if f['name'] == fn)
            if fk == 'static' and ft != t:
                continue
            callees.append(fn)
        callees = callees[-6:]
        attr = {'global': '', 'static': 'static ', 'weak': '__attribute__((weak)) ', 'hidden': '__attribute__((visibility("hidden"))) ',
                'noinline': '__attribute__((noinline)) '}[kind]
        style = r.randint(0, 6)
        lines = ['%sint %s(int x) {' % (attr, nm)]
        if style == 0:
            # dense switch -> jump table
            n = r.randint(5, 14)
            lines.append('  switch ((unsigned)x %% %du) {' % (n + 2))
            for i in range(n):
                lines.append('  case %d: return %s;' % (i, self.expr(t, callees)))
            lines.append('  default: return %d;' % r.randint(0, 99))
            lines.append('  }')
        elif style == 1:
            # loop + static local
            lines.append('  static int st = %d; int s = 0;' % r.randint(0, 9))
            lines.append('  for (int i = 0; i < 5; i++) s += %s + i;' % self.expr(t, callees))
            lines.append('  st += s & 0xff; return s ^ st;')
        elif style == 2:
            # big stack frame
            n = r.choice([100, 5000, 20000, 70000])
            lines.append('  volatile char buf[%d]; int s = 0;' % n)
            lines.append('  for (int i = 0; i < %d; i += %d) buf[i] = (char)(i + x);' % (n, max(1, n // 50)))
            lines.append('  for (int i = 0; i < %d; i += %d) s += buf[i];' % (n, max(1, n // 50)))
            lines.append('  return s + %s;' % self.expr(t, callees))
        elif style == 3:
            # struct copy
            lines.append('  static struct Big gb = {{%s}};' % ','.join(str(r.randint(0, 9)) for _ in range(8)))
            lines.append('  struct Big b = gb; b.a[(unsigned)x % 8u] += x; gb = b; return b.a[3] + b.a[(unsigned)(x+1) % 8u];')
        elif style == 4:
            # bounded recursion
            lines.append('  if (x <= 1 || x > 15) return x & 7;')
            lines.append('  return %s(x - 1) + %s(x - 2) %% 7;' % (nm, nm))
        elif style == 5:
            # function-pointer table local
            fs = (callees + ['helper'])[-4:]
            lines.append('  static int (*const tab[])(int) = {%s};' % ','.join(fs))
            lines.append('  return tab[(unsigned)x %% %du](x) + %s;' % (len(fs), self.expr(t, callees)))
        else:
            lines.append('  return %s;' % self.expr(t, callees))
        lines.append('}')
        return '\n'.join(lines)

    def ptr_data(self, t):
        r = self.r
        nm = self.name('pd')
        c = r.randint(0, 8)
        tu = self.tus[t]
        gs = [g for g in self.globals if g['tu'] == t or not g['local']]
        fns = [f for f in self.funcs if (f['tu'] == t or f['kind'] != 'static') and f['kind'] != 'weakcoll']
        cq = r.choice(['', 'const ', 'static ', 'static const '])
        ptrq = '* const ' if 'const' in cq else '*'
        if c <= 2 and gs:
            g = r.choice(gs)
            i = r.randrange(g['n'])
            tq = 'const ' if g['kind'] in ('const', 'constglobal') else ''
            tu['defs'].append('%s%sint %s%s = &%s[%d];' % (cq.replace('const ', ''), tq, ptrq, nm, g['name'], i))
            tu['checks'].append('printf("%s %%d\\n", *%s);' % (nm, nm))
        elif c == 3:
            # string literal pointer with offset
            lit = self.lit()
            off = r.randint(0, max(0, len(lit) - 3))
            tu['defs'].append('%sconst char %s%s = %s + %d;' % (cq.replace('const ', ''), ptrq, nm, lit, off))
            tu['checks'].append('printf("%s [%%s]\\n", %s);' % (nm, nm))
        elif c == 4 and fns:
            fs = [r.choice(fns)['name'] for _ in range(r.randint(1, 6))] + ['helper']
            tu['defs'].append('%sint (%s%s[])(int) = {%s};' % (cq.replace('const ', ''), ptrq, nm, ','.join(fs)))
            tu['checks'].append('for (unsigned i = 0; i < %d; i++) printf("%s %%u %%d\\n", i, %s[i]((int)i));' % (len(fs), nm, nm))
        elif c == 5 and gs and fns:
            g = r.choice(gs)
            if g['kind'] in ('const', 'constglobal'):
                return
            f = r.choice(fns)['name']
            tu['defs'].append('%sstruct S %s = {%d, %s, %s, &%s[%d], %d};' % (cq, nm, r.randint(0, 99), self.lit(), f, g['name'], r.randrange(g['n']), r.randint(-9, 9)))
            tu['checks'].append('printf("%s %%d %%s %%d %%d %%ld\\n", %s.a, %s.s, %s.f(2), *%s.p, %s.l);' % ((nm,) * 6))
        elif c == 6:
            # ext data with addend (bind addend)
            k = r.choice([0, 1, 3, 60, 63, 64, 65, 255, 256, 1000, 2000, -1, -2, -64, -100])
            tu['defs'].append('%sint %s%s = &ext_data_arr[%d];' % (cq.replace('const ', ''), ptrq, nm, k))
            if k >= 0:
                tu['checks'].append('printf("%s %%d\\n", *%s);' % (nm, nm))
            else:
                tu['checks'].append('printf("%s %%d\\n", %s[%d]);' % (nm, nm, -k))
        elif c == 7:
            # array of string pointers
            lits = [self.lit() for _ in range(r.randint(1, 5))]
            tu['defs'].append('%sconst char %s%s[] = {%s};' % (cq.replace('const ', ''), ptrq, nm, ','.join(lits)))
            tu['checks'].append('for (unsigned i = 0; i < %d; i++) printf("%s %%u [%%s] %%lu\\n", i, %s[i], strlen(%s[i]));' % (len(lits), nm, nm, nm))
        elif c == 8 and gs:
            # pointer to pointer
            g = r.choice(gs)
            if g['kind'] in ('const', 'constglobal'):
                return
            i = r.randrange(g['n'])
            tu['defs'].append('static int *%s_in = &%s[%d];' % (nm, g['name'], i))
            tu['defs'].append('%sint *%s%s = &%s_in;' % (cq.replace('const ', ''), ptrq, nm, nm))
            tu['checks'].append('printf("%s %%d\\n", **%s);' % (nm, nm))

    def tls(self, t):
        r = self.r
        nm = self.name('tv')
        tu = self.tus[t]
        c = r.randint(0, 3)
        st = r.random() < 0.3
        sq = 'static ' if st else ''
        if c == 0:
            tu['defs'].append('%s__thread int %s = %d;' % (sq, nm, r.randint(1, 99)))
            typ = 'int'
        elif c == 1:
            n = r.randint(1, 300)
            tu['defs'].append('%s__thread int %s[%d];' % (sq, nm, n))
            tu['checks'].append('%s[%d] += 5;' % (nm, n - 1))
            tu['checks'].append('printf("%s %%d\\n", %s[%d]);' % (nm, nm, n - 1))
            return
        elif c == 2:
            gs = [g for g in self.globals if (g['tu'] == t or not g['local']) and g['kind'] not in ('const', 'constglobal')]
            if not gs:
                return
            g = r.choice(gs)
            tu['defs'].append('%s__thread int *%s = &%s[%d];' % (sq, nm, g['name'], r.randrange(g['n'])))
            tu['checks'].append('printf("%s %%d\\n", *%s);' % (nm, nm))
            return
        else:
            tu['defs'].append('%s__thread long long %s = %dLL;' % (sq, nm, r.randint(-10**12, 10**12)))
            tu['checks'].append('%s++; printf("%s %%lld\\n", %s);' % (nm, nm, nm))
            return
        tu['checks'].append('%s += 3; printf("%s %%d\\n", %s);' % (nm, nm, nm))
        if not st:
            self.tlsglobals = getattr(self, 'tlsglobals', []) + [nm]
            for t2 in range(self.ntu):
                if t2 != t:
                    self.tus[t2]['decls'].append('extern __thread int %s;' % nm)
                    self.tus[t2]['checks'].append('printf("x%s %%d\\n", %s);' % (nm, nm))

    def extra(self, t):
        r = self.r
        tu = self.tus[t]
        c = r.randint(0, 7)
        nm = self.name('ex')
        gs = [g for g in self.globals if (g['tu'] == t or not g['local']) and g['kind'] not in ('const', 'constglobal')]
        if c == 5 and gs:
            n = r.choice([600, 2100, 5000])
            picks = [r.choice(gs) for _ in range(7)]
            ents = []
            for i in range(n):
                g = picks[i % 7]
                ents.append('&%s[%d]' % (g['name'], (i * 13) % g['n']))
            tu['defs'].append('%sint *%s[%d] = {%s};' % (r.choice(['', 'static ']), nm, n, ','.join(ents)))
            tu['checks'].append('{ long s = 0; for (int i = 0; i < %d; i++) s = s * 3 + *%s[i]; printf("%s %%ld\\n", s); }' % (n, nm, nm))
            return
        if c == 6 and gs:
            n = r.randint(1, 20)
            ents = []
            for i in range(n):
                g = r.choice(gs)
                ents.append('{%d, &%s[%d], %d}' % (i, g['name'], r.randrange(g['n']), i * 2))
            tu['defs'].append('#pragma pack(push, 4)\nstruct %s_t { int a; int *p; short b; } %s[%d] = {%s};\n#pragma pack(pop)' % (nm, nm, n, ','.join(ents)))
            tu['checks'].append('for (int i = 0; i < %d; i++) printf("%s %%d %%d %%d\\n", %s[i].a, *%s[i].p, %s[i].b);' % (n, nm, nm, nm, nm))
            return
        if c == 7:
            secs = [g for g in self.globals if g['tu'] == t and g['kind'] == 'section']
            if secs:
                for g in secs:
                    sec = g['sect']
                    tu['decls'].append('extern char %s_s%s __asm("section$start$__DATA$%s"); extern char %s_e%s __asm("section$end$__DATA$%s");' % (nm, g['name'], sec, nm, g['name'], sec))
                    tu['checks'].append('{ char *volatile s = &%s_s%s, *volatile e = &%s_e%s; char *a = (char*)%s; printf("%s sect %%d %%d\\n", s <= a && a + sizeof(%s) <= e, (int)(e > s)); }' % (nm, g['name'], nm, g['name'], g['name'], nm, g['name']))
            return
        if c == 0:
            # user varargs
            tu['funcs'].append('static int %s(int n, ...) { __builtin_va_list ap; __builtin_va_start(ap, n); int s = 0; for (int i = 0; i < n; i++) s = s * 3 + __builtin_va_arg(ap, int); __builtin_va_end(ap); return s; }' % nm)
            args = [str(r.randint(-9, 9)) for _ in range(r.randint(1, 10))]
            tu['checks'].append('printf("%s %%d\\n", %s(%d, %s));' % (nm, nm, len(args), ','.join(args)))
        elif c == 1:
            # printf with many args incl long long and strings
            tu['checks'].append('printf("%s %%d %%s %%lld %%u %%x %%c %%s %%d %%d %%d\\n", 1, %s, -5LL, 7u, 255u, 65, %s, 8, 9, 10);' % (nm, self.lit(), self.lit()))
        elif c == 2:
            # import function pointer
            tu['defs'].append('static int (*%s)(const char*) = puts;' % nm)
            tu['checks'].append('%s("%s via ptr");' % (nm, nm))
        elif c == 3:
            # floating constants (literal8/16)
            tu['funcs'].append('static int %s(int x) { double d = x * %r + %r; return (int)(d * 100.0); }' % (nm, r.uniform(-3, 3), r.uniform(-3, 3)))
            tu['checks'].append('printf("%s %%d %%d\\n", %s(3), %s(-7));' % (nm, nm, nm))
        else:
            # heap + string ops
            tu['checks'].append('{ char *p = malloc(32); memset(p, 0, 32); memcpy(p, %s, 4); printf("%s [%%s] %%d\\n", p, strcmp(p, "alp")); free(p); }' % ('"alphabet"', nm))


if __name__ == '__main__':
    seed = int(sys.argv[1]); outdir = sys.argv[2]
    opts = json.loads(sys.argv[3]) if len(sys.argv) > 3 else {}
    os.makedirs(outdir, exist_ok=True)
    g = Gen(seed, opts)
    files = g.gen()
    for k, v in files.items():
        open(os.path.join(outdir, k), 'w').write(v)
    print(' '.join(sorted(files)))
