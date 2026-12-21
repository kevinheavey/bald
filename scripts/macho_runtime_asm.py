"""Self-checking assembly units for scripts/difftest-macho-runtime.py:
relocation forms whose results C code checks independently of layout."""


def gen_asm(g, arch, r):
    arrs = [x for x in g.globals if not x['local']]
    fns = [f for f in g.funcs if f['kind'] in ('global', 'weak', 'hidden', 'noinline')]
    if not arrs:
        return None
    s = []   # asm lines
    c = ['int printf(const char*, ...);', 'extern int ext_data_arr[];', 'int puts(const char*);', 'typedef unsigned long u64;',
         'typedef long long i64;']
    decl = set()

    def cdecl(x):
        if x['name'] in decl:
            return
        decl.add(x['name'])
        if 'n' in x:
            c.append('extern %sint %s[%d];' % ('const ' if x['kind'] == 'constglobal' else '', x['name'], x['n']))
        else:
            c.append('int %s(int);' % x['name'])
    checks = []
    k = 0
    s.append('.section __DATA,__data')
    s.append('.p2align 3')
    # --- absolute pointers with addends
    for _ in range(r.randint(2, 8)):
        k += 1
        a = r.choice(arrs + fns) if fns else r.choice(arrs)
        cdecl(a)
        add = r.choice([0, 4, 8, -4, -8, 100, 4096, 1 << 20, 3])
        s.append('.globl _zq%d' % k)
        s.append('_zq%d: .quad _%s%+d' % (k, a['name'], add))
        c.append('extern char *zq%d;' % k)
        checks.append('printf("zq%d %%d\\n", zq%d == (char*)%s%+d);' % (k, k, a['name'], add))
    # --- imports with addends
    for _ in range(r.randint(0, 4)):
        k += 1
        add = r.choice([0, 4, 252, 256, 1020, 4000, -4, -400, 100000, 1 << 24])
        s.append('.globl _zq%d' % k)
        s.append('_zq%d: .quad _ext_data_arr%+d' % (k, add))
        c.append('extern char *zq%d;' % k)
        checks.append('printf("zqe%d %%d\\n", zq%d == (char*)ext_data_arr%+d);' % (k, k, add))
    # --- 32/64-bit differences between symbols
    for _ in range(r.randint(1, 6)):
        k += 1
        cand = arrs + fns
        a = r.choice(cand); b = dict(name=r.choice(['zanc0', 'zanc1', 'zanc2']))
        a = dict(name=r.choice(['zanc0', 'zanc1', 'zanc2', 'zanc3']))
        add = r.choice([0, 1, -1, 12, -100])
        width = r.choice(['quad', 'long'])
        s.append('.globl _zd%d' % k)
        s.append('_zd%d: .%s _%s - _%s %+d' % (k, width, a['name'], b['name'], add))
        if width == 'long':
            s.append('.p2align 3')
        ctype = 'i64' if width == 'quad' else 'int'
        c.append('extern %s zd%d;' % (ctype, k))
        checks.append('printf("zd%d %%d\\n", (i64)zd%d == (i64)((char*)%s - (char*)%s %+d));' % (k, k, a['name'], b['name'], add))
    # --- pc-relative 32-bit in data: target - .
    for _ in range(r.randint(1, 4)):
        k += 1
        a = r.choice(arrs + fns)
        a = dict(name=r.choice(['zanc0', 'zanc1', 'zanc2', 'zanc3']))
        add = r.choice([0, 8, -8])
        s.append('.globl _zp%d' % k)
        s.append('_zp%d: .long _%s - _zp%d %+d' % (k, a['name'], k, add))
        s.append('.p2align 2')
        c.append('extern int zp%d;' % k)
        checks.append('printf("zp%d %%d\\n", (char*)&zp%d + zp%d == (char*)%s %+d);' % (k, k, k, a['name'], add))
    # --- local label differences / pointer to local label
    k += 1
    s.append('Lloc%d: .quad 0x1122334455667788' % k)
    s.append('.globl _zl%d' % k)
    s.append('_zl%d: .quad Lloc%d' % (k, k))
    s.append('.globl _zm%d' % k)
    s.append('_zm%d: .quad _zl%d - Lloc%d' % (k, k, k))
    c.append('extern u64 *zl%d; extern i64 zm%d;' % (k, k))
    checks.append('printf("zl%d %%d %%d\\n", *zl%d == 0x1122334455667788ULL, zm%d);' % (k, k, k))
    # --- GOT-relative data (personality style)
    if r.random() < 0.7:
        k += 1
        a = r.choice(arrs + fns)
        cdecl(a)
        imp = r.random() < 0.4
        tgt = '_ext_data_arr' if imp else '_' + a['name']
        ctgt = 'ext_data_arr' if imp else a['name']
        s.append('.globl _zg%d' % k)
        if arch == 'arm64':
            s.append('_zg%d: .long %s@GOT - .' % (k, tgt))
        else:
            s.append('_zg%d: .long %s@GOTPCREL+4' % (k, tgt))
        s.append('.p2align 3')
        c.append('extern int zg%d;' % k)
        checks.append('printf("zg%d %%d\\n", *(char**)((char*)&zg%d + zg%d) == (char*)%s);' % (k, k, k, ctgt))
    # --- code: address materialisation with addends, GOT loads, stores with immediates
    s.append('.text')
    for _ in range(r.randint(2, 8)):
        k += 1
        kind = r.randint(0, 3)
        imp = r.random() < 0.2
        a = r.choice(arrs)
        cdecl(a)
        tgt = '_ext_data_arr' if imp else '_' + a['name']
        ctgt = 'ext_data_arr' if imp else a['name']
        s.append('.globl _zf%d' % k)
        s.append('.p2align 2')
        s.append('_zf%d:' % k)
        if kind == 0 and not imp:
            add = r.choice([0, 4, 8, 4096, 100, 65536])
            if arch == 'arm64':
                s.append('  adrp x0, %s@PAGE%+d' % (tgt, add) if add else '  adrp x0, %s@PAGE' % tgt)
                s.append('  add x0, x0, %s@PAGEOFF%+d' % (tgt, add) if add else '  add x0, x0, %s@PAGEOFF' % tgt)
                s.append('  ret')
            else:
                s.append('  leaq %s%+d(%%rip), %%rax' % (tgt, add))
                s.append('  ret')
            c.append('char *zf%d(void);' % k)
            checks.append('printf("zf%d %%d\\n", zf%d() == (char*)%s%+d);' % (k, k, ctgt, add))
        elif kind == 1 or imp:
            add = r.choice([0, 4, 40])
            if arch == 'arm64':
                s.append('  adrp x0, %s@GOTPAGE' % tgt)
                s.append('  ldr x0, [x0, %s@GOTPAGEOFF]' % tgt)
                if add:
                    s.append('  add x0, x0, #%d' % add)
                s.append('  ret')
            else:
                s.append('  movq %s@GOTPCREL(%%rip), %%rax' % tgt)
                if add:
                    s.append('  addq $%d, %%rax' % add)
                s.append('  ret')
            c.append('char *zf%d(void);' % k)
            checks.append('printf("zf%d %%d\\n", zf%d() == (char*)%s+%d);' % (k, k, ctgt, add))
        elif kind == 2 and a['kind'] != 'constglobal':
            # store immediate at sym+off (x86: SIGNED_1/2/4 ; arm64: scaled stores)
            n = a['n']
            idx = r.randrange(n)
            off = idx * 4
            sz = r.choice([1, 2, 4])
            val = r.randint(1, 120)
            if arch == 'arm64':
                s.append('  adrp x8, %s@PAGE' % tgt)
                s.append('  add x8, x8, %s@PAGEOFF' % tgt)
                s.append('  mov w9, #%d' % val)
                ins = {1: 'strb', 2: 'strh', 4: 'str'}[sz]
                s.append('  %s w9, [x8, #%d]' % (ins, off))
                # also scaled pageoff form
                s.append('  adrp x10, %s@PAGE%+d' % (tgt, off) if off else '  adrp x10, %s@PAGE' % tgt)
                ld = {1: 'ldrb', 2: 'ldrh', 4: 'ldr'}[sz]
                s.append('  %s w0, [x10, %s@PAGEOFF%+d]' % (ld, tgt, off) if off else '  %s w0, [x10, %s@PAGEOFF]' % (ld, tgt))
                s.append('  ret')
            else:
                suf = {1: 'b', 2: 'w', 4: 'l'}[sz]
                s.append('  mov%s $%d, %s%+d(%%rip)' % (suf, val, tgt, off))
                s.append('  movz%sl %s%+d(%%rip), %%eax' % (suf, tgt, off) if sz < 4 else '  movl %s%+d(%%rip), %%eax' % (tgt, off))
                s.append('  ret')
            c.append('int zf%d(void);' % k)
            mask = (1 << (8 * sz)) - 1
            checks.append('{ int v = zf%d(); printf("zf%d %%d %%d\\n", v, (%s[%d] & %d) == %d); }' % (k, k, ctgt, idx, mask, val))
        else:
            # 64-bit load of a pointer-sized value from aligned data: use zq table
            s.append('  adrp x0, _zl%d@PAGE' % (k - 1) if False else ('  nop' if arch == 'arm64' else '  nop'))
            if arch == 'arm64':
                s.append('  mov x0, #%d' % (k & 0xfff))
            else:
                s.append('  movl $%d, %%eax' % (k & 0xfff))
            s.append('  ret')
            c.append('int zf%d(void);' % k)
            checks.append('printf("zf%d %%d\\n", zf%d());' % (k, k))
    # --- calls from asm into C functions and imports (branch relocs / stubs)
    if fns:
        k += 1
        f = r.choice(fns)
        cdecl(f)
        s.append('.globl _zc%d' % k)
        s.append('.p2align 2')
        s.append('_zc%d:' % k)
        if arch == 'arm64':
            s += ['  stp x29, x30, [sp, #-16]!', '  mov x29, sp', '  bl _%s' % f['name'], '  ldp x29, x30, [sp], #16', '  b _%s' % f['name']]
        else:
            s += ['  pushq %rbp', '  movq %rsp, %rbp', '  callq _%s' % f['name'], '  movl %eax, %edi', '  popq %rbp', '  jmp _%s' % f['name']]
        c.append('int zc%d(int);' % k)
        checks.append('printf("zc%d %%d %%d\\n", zc%d(3), %s(%s(3)));' % (k, k, f['name'], f['name']))
    k += 1
    s.append('.globl _zi%d' % k)
    s.append('.p2align 2')
    s.append('_zi%d:' % k)
    if arch == 'arm64':
        s += ['  b _puts']
    else:
        s += ['  jmp _puts']
    c.append('int zi%d(const char*);' % k)
    checks.append('zi%d("tail-call to import");' % k)
    s.append('.section __DATA,__data')
    s.append('.globl _zanc0')
    s.append('_zanc0: .quad 0')
    s.append('.section __TEXT,__const')
    s.append('.globl _zanc1')
    s.append('_zanc1: .quad 1')
    s.append('.text')
    s.append('.globl _zanc2')
    s.append('_zanc2: ret')
    s.append('.section __DATA,__zother')
    s.append('.globl _zanc3')
    s.append('_zanc3: .quad 3')
    c.append('extern char zanc0[], zanc1[], zanc2[], zanc3[];')
    c.append('void checkz(void) {')
    c += ['  ' + x for x in checks]
    c.append('}')
    s.append('.subsections_via_symbols')
    return '\n'.join(s) + '\n', '\n'.join(c) + '\n'


def gen_asm2(arch, r):
    """non-subsections file + alt_entry + absolute + aliases. returns (ty.s, tyc.c, order_syms)"""
    s = []
    c = ['int printf(const char*, ...);', 'typedef long long i64;']
    chk = []
    order = []
    # non-subsections: functions calling each other through local labels
    s.append('.text')
    n = r.randint(2, 4)
    for i in range(n):
        s.append('.globl _zy%d' % i)
        s.append('.p2align 2')
        s.append('_zy%d:' % i)
        s.append('Lzy%d:' % i)
        if i + 1 < n:
            if arch == 'arm64':
                s += ['  stp x29, x30, [sp, #-16]!', '  bl Lzy%d' % (i + 1), '  add w0, w0, #%d' % (i + 1), '  ldp x29, x30, [sp], #16', '  ret']
            else:
                s += ['  pushq %rbp', '  callq Lzy%d' % (i + 1), '  addl $%d, %%eax' % (i + 1), '  popq %rbp', '  retq']
        else:
            if arch == 'arm64':
                s += ['  mov w0, #%d' % (50 + i), '  ret']
            else:
                s += ['  movl $%d, %%eax' % (50 + i), '  retq']
        c.append('int zy%d(void);' % i)
        chk.append('printf("zy%d %%d\\n", zy%d());' % (i, i))
        order.append('_zy%d' % i)
    # data in a non-subsections file accessed relative to the first symbol
    s.append('.section __DATA,__data')
    s.append('.p2align 3')
    m = r.randint(2, 4)
    for i in range(m):
        s.append('.globl _zyd%d' % i)
        s.append('_zyd%d: .quad %d' % (i, 1000 + i))
        order.append('_zyd%d' % i)
    s.append('.text')
    s.append('.globl _zyget')
    s.append('.p2align 2')
    s.append('_zyget:')
    if arch == 'arm64':
        s += ['  adrp x8, _zyd0@PAGE', '  add x8, x8, _zyd0@PAGEOFF', '  ldr x0, [x8, w0, uxtw #3]', '  ret']
    else:
        s += ['  leaq _zyd0(%rip), %rcx', '  movl %edi, %edi', '  movq (%rcx,%rdi,8), %rax', '  retq']
    c.append('i64 zyget(unsigned);')
    for i in range(m):
        chk.append('printf("zyget%d %%lld\\n", zyget(%d));' % (i, i))
    order.append('_zyget')
    # absolute symbol + alias
    v = r.choice([0x12345, 0x7fff0000, 0x1000, 0x10])
    s.append('.globl _zabs')
    s.append('_zabs = %d' % v)
    s.append('.section __DATA,__data')
    s.append('.p2align 3')
    s.append('.globl _zabsp')
    s.append('_zabsp: .quad _zabs')
    s.append('.globl _zabsp2')
    s.append('_zabsp2: .quad _zabs + 16')
    c.append('extern char zabs[]; extern char *zabsp, *zabsp2;')
    chk.append('printf("zabs %%d %%d %%d\\n", (i64)zabs == %d, (i64)zabsp == %d, (i64)zabsp2 == %d);' % (v, v, v + 16))
    c.append('void checky(void) {')
    c += ['  ' + x for x in chk]
    c.append('}')
    return '\n'.join(s) + '\n', '\n'.join(c) + '\n', order


def gen_asm3(arch, r):
    """subsections file with alt_entry symbols."""
    s = ['.section __DATA,__data', '.p2align 3']
    c = ['int printf(const char*, ...);', 'typedef long long i64;']
    chk = []
    order = []
    s.append('.globl _zw0')
    s.append('_zw0: .quad 7')
    for i in range(1, r.randint(2, 4)):
        s.append('.globl _zw%d' % i)
        s.append('.alt_entry _zw%d' % i)
        s.append('_zw%d: .quad %d' % (i, 7 + i))
    for i in range(r.randint(1, 3)):
        s.append('.globl _zwo%d' % i)
        s.append('_zwo%d: .quad %d' % (i, 70 + i))
        order.append('_zwo%d' % i)
    k = len([x for x in s if x.startswith('_zw') and not x.startswith('_zwo')])
    for i in range(k):
        c.append('extern i64 zw%d;' % i)
        chk.append('printf("zw%d %%d %%lld\\n", (char*)&zw%d - (char*)&zw0, zw%d);' % (i, i, i))
        order.append('_zw%d' % i)
    s.append('.text')
    s.append('.globl _zwf')
    s.append('.p2align 2')
    s.append('_zwf:')
    if arch == 'arm64':
        s += ['  mov w0, #1']
    else:
        s += ['  movl $1, %eax']
    s.append('.globl _zwf2')
    s.append('.alt_entry _zwf2')
    s.append('_zwf2:')
    if arch == 'arm64':
        s += ['  add w0, w0, #2', '  ret']
    else:
        s += ['  addl $2, %eax', '  retq']
    c.append('int zwf(void); int zwf2(void);')
    chk.append('printf("zwf %d\\n", zwf());')
    order += ['_zwf2', '_zwf']
    s.append('.subsections_via_symbols')
    c.append('void checkw(void) {')
    c += ['  ' + x for x in chk]
    c.append('}')
    return '\n'.join(s) + '\n', '\n'.join(c) + '\n', order
