"""An assembly file with sections and symbols that compilers seldom write,
for scripts/fuzz-macho-options.py: literal pools, pointer sections, bounds
of sections, pointers around the ends of pages, zero-filled sections of odd
sizes and thread-locals with an alignment. `checkrare` in the C file prints
what the program sees."""

PAGE = 0x4000


def gen(arch, r):
    arm = arch == 'arm64'
    s, checks = [], []
    c = ['int printf(const char*, ...);', 'typedef unsigned long u64;', 'typedef long long i64;',
         'extern int ext_data_arr[];', 'int puts(const char*);', 'int abs(int);']

    def label(name, scope=None):
        scope = r.choice(['.globl', '.globl', '.private_extern']) if scope is None else scope
        if scope:
            s.append('.globl %s' % name)
            if scope != '.globl':
                s.append('%s %s' % (scope, name))
        s.append('%s:' % name)

    def address(name, target, got=False):
        """A function that returns the address of `target`."""
        s.append('.text')
        s.append('.p2align 2')
        label('_' + name)
        if arm and got:
            s.extend(['  adrp x0, %s@GOTPAGE' % target, '  ldr x0, [x0, %s@GOTPAGEOFF]' % target, '  ret'])
        elif arm:
            s.extend(['  adrp x0, %s@PAGE' % target, '  add x0, x0, %s@PAGEOFF' % target, '  ret'])
        elif got:
            s.extend(['  movq %s@GOTPCREL(%%rip), %%rax' % target, '  ret'])
        else:
            s.extend(['  leaq %s(%%rip), %%rax' % target, '  ret'])
        c.append('char *%s(void);' % name)

    if r.random() < 0.6:
        # Equal literals may be merged, so check only what they hold.
        for size, directive in ((4, '.long'), (8, '.quad'), (16, '.quad')):
            s.append('.section __TEXT,__literal%d,%dbyte_literals' % (size, size))
            s.append('.p2align %d' % {4: 2, 8: 3, 16: 4}[size])
            values = [r.randint(1, 4) for _ in range(r.randint(1, 4))]
            for i, v in enumerate(values):
                s.append('Llit%d_%d: %s %d%s' % (size, i, directive, v, ', %d' % v if size == 16 else ''))
            for i, v in enumerate(values):
                address('raLit%d_%d' % (size, i), 'Llit%d_%d' % (size, i))
                checks.append('printf("literal %%d\\n", (int)*(%s *)raLit%d_%d() == %d);'
                              % ('int' if size == 4 else 'i64', size, i, v))
    if r.random() < 0.6:
        words = [r.choice(['tail', 'a tail', 'long tail', '', 'x', 'tail']) for _ in range(r.randint(1, 5))]
        s.append(r.choice(['.cstring', '.section __TEXT,__names,cstring_literals']))
        for i, w in enumerate(words):
            s.append('Lstr%d: .asciz "%s"' % (i, w))
        place = r.choice(['.data', '.section __DATA,__const', '.section __DATA,__lits,literal_pointers'])
        s += [place, '.p2align 3']
        for i, w in enumerate(words):
            at = 0 if place.endswith('literal_pointers') else r.randint(0, len(w))
            label('_rs%d' % i, '')
            s.append('  .quad Lstr%d%s' % (i, '+%d' % at if at else ''))
        for i in range(len(words)):
            address('raStr%d' % i, '_rs%d' % i)
            checks.append('printf("string [%%s]\\n", *(char **)raStr%d());' % i)
    if r.random() < 0.6:
        place = r.choice(['__DATA,__nl_symbol_ptr', '__DATA,__got', '__DATA,__mine'])
        s += ['.section %s,non_lazy_symbol_pointers' % place, '.p2align 3']
        slots = r.sample(['_ext_data_arr', '_rare_hidden', '_rare_global', '_rare_weak', '_puts'], r.randint(1, 4))
        for i, name in enumerate(slots):
            s += ['Lslot%d:' % i, '.indirect_symbol %s' % name, '  .quad 0']
        for i, name in enumerate(slots):
            address('raSlot%d' % i, 'Lslot%d' % i)
            if name == '_rare_hidden':
                address('raHidden%d' % i, name)
                checks.append('printf("slot %%d\\n", *(char **)raSlot%d() == raHidden%d());' % (i, i))
            else:
                checks.append('printf("slot %%d\\n", *(char **)raSlot%d() == (char *)%s);' % (i, name[1:]))
    c.append('extern u64 rare_global[], rare_weak[];')
    s += ['.data', '.p2align 3', '.private_extern _rare_hidden', '_rare_hidden: .quad 5']
    s += ['.globl _rare_global', '_rare_global: .quad 6']
    s += [r.choice(['.data', '.section __DATA,__coal,coalesced', '.section __TEXT,__const']), '.p2align 3',
          '.globl _rare_weak', r.choice(['.weak_definition _rare_weak', '.weak_def_can_be_hidden _rare_weak']),
          '_rare_weak: .quad 7']
    checks.append('printf("rare %d %d\\n", (int)*rare_global, (int)*rare_weak);')
    if r.random() < 0.6:
        place = (r.choice(['__DATA', '__RARE', '__MINE']), '__edge')
        size = r.choice([8, 24, PAGE - 8, PAGE, PAGE + 8, 3 * PAGE])
        s += ['.section %s,%s' % place, '.p2align 3', '_edge:', '  .space %d' % (size - 8), '  .quad 9']
        address('raEdge', '_edge')
        for what in ('start', 'end'):
            address('raBound_' + what, 'section$%s$%s$%s' % (what, *place))
        checks.append('printf("bounds %%d %%d\\n", raEdge() == raBound_start(), '
                      '(int)(raBound_end() - raBound_start()) == %d);' % size)
        checks.append('printf("last %%d\\n", (int)*(u64 *)(raEdge() + %d));' % (size - 8))
    if r.random() < 0.3:
        segment = r.choice(['__DATA', '__TEXT'])
        for what in ('start', 'end'):
            address('raSeg_' + what, 'segment$%s$%s' % (what, segment))
        checks.append('printf("segment %d\\n", raSeg_start() != raSeg_end());')
    if r.random() < 0.7:
        # Pointers on both sides of page ends, and pages without any.
        s += ['.section ' + r.choice(['__DATA,__pages', '__DATA,__const', '__RARE,__pages']), '.p2align 14', '_pages:']
        at = 0
        for page in range(r.randint(1, 5)):
            if r.random() < 0.3:
                continue
            for off in sorted(r.sample([0, 4 if r.random() < 0.2 else 8, 16, 2048, 4088, PAGE - 16, PAGE - 8],
                                       r.randint(1, 5))):
                off += page * PAGE
                if off < at:
                    continue
                if off > at:
                    s.append('  .space %d' % (off - at))
                name, add = r.choice([('_rare_global', 0), ('_ext_data_arr', 0), ('_rare_weak', 0), ('_puts', 0),
                                      ('_rare_global', r.choice([1, 255, 256, 65536])),
                                      ('_ext_data_arr', r.choice([1, 127, 255, 256, 0x7fffff]))])
                s.append('  .quad %s+%d' % (name, add))
                at = off + 8
                checks.append('printf("page %%d %%d\\n", %d, *(char **)(raPages() + %d) == (char *)%s + %d);'
                              % (off, off, name[1:], add))
        s.append('  .quad 0')
        address('raPages', '_pages')
    if r.random() < 0.6:
        for i in range(r.randint(1, 3)):
            size = r.choice([1, 7, 0x3fff, PAGE, PAGE + 1, 0x100000])
            align = r.choice([0, 3, 6, 12, 14])
            place = r.choice(['__DATA,__bss', '__DATA,__common', '__DATA,__zmine', '__ZERO,__zero'])
            s.append('.zerofill %s,_zf%d,%d,%d' % (place, i, size, align))
            address('raZero%d' % i, '_zf%d' % i)
            checks.append('{ char *p = raZero%d(); p[%d]++; printf("zero %%d %%d\\n", (int)((u64)p %% %d), p[%d]); }'
                          % (i, size - 1, 1 << align, size - 1))
    if r.random() < 0.5:
        for i in range(r.randint(1, 3)):
            align = r.choice([0, 2, 3, 4])
            size = r.choice([8, 16, 24, 33])
            name = '_rtl%d' % i
            if r.random() < 0.5:
                s.append('.tbss %s$tlv$init, %d, %d' % (name, size, align))
            else:
                s += ['.section __DATA,__thread_data,thread_local_regular', '.p2align %d' % align,
                      '%s$tlv$init:' % name, '  .byte %d' % r.randint(1, 100), '  .space %d' % (size - 1)]
            s.append('.section __DATA,__thread_vars,thread_local_variables')
            label(name)
            s += ['  .quad __tlv_bootstrap', '  .quad 0', '  .quad %s$tlv$init' % name]
            s += ['.text', '.p2align 2', '.globl _raTl%d' % i, '_raTl%d:' % i]
            if arm:
                s += ['  stp x29, x30, [sp, #-16]!', '  adrp x0, %s@TLVPPAGE' % name,
                      '  ldr x0, [x0, %s@TLVPPAGEOFF]' % name, '  ldr x8, [x0]', '  blr x8',
                      '  ldp x29, x30, [sp], #16', '  ret']
            else:
                s += ['  pushq %rbp', '  movq %s@TLVP(%%rip), %%rdi' % name, '  callq *(%rdi)', '  popq %rbp', '  ret']
            c.append('char *raTl%d(void);' % i)
            checks.append('{ char *p = raTl%d(); printf("tl %%d %%d\\n", *p, (int)((u64)p %% %d)); (*p)++; }'
                          % (i, 1 << align))
    if r.random() < 0.5:
        for i in range(r.randint(1, 3)):
            place = r.choice(['__DATA,__mod_init_func,mod_init_funcs', '__DATA,__mod_term_func,mod_term_funcs',
                              '__DATA_CONST,__mod_init_func,mod_init_funcs'])
            s += ['.section ' + place, '.p2align 3', '  .quad _hook%d' % i]
            c.append('__attribute__((visibility("hidden"))) void hook%d(void) { printf("hook %d\\n"); }' % (i, i))
    if r.random() < 0.4:
        place = r.choice(['__keep,regular,no_dead_strip', '__support,regular,live_support'])
        s += ['.section __DATA,' + place, '.p2align 3', '  .quad _rare_global', '  .quad _ext_data_arr']
    if r.random() < 0.4:
        # An absolute name, visible or not.
        value = r.choice([0, 1, 0x1234, 0x7fffffff, 0x123456789a])
        # Rarely: ld64.lld exports it at a wrong address, and then the
        # checkers cannot compare the images.
        if r.random() < 0.15:
            s.append('.globl _rare_abs')
        s += ['_rare_abs = %d' % value, '.data', '.p2align 3', '.globl _rabs', '_rabs: .quad _rare_abs']
        c.append('extern u64 rabs;')
        checks.append('printf("zabs %%d\\n", rabs == %dUL);' % value)
    if r.random() < 0.4:
        s += ['.weak_reference _abs', '.data', '.p2align 3', '.globl _rmaybe', '_rmaybe: .quad _abs']
        c.append('extern char *rmaybe;')
        checks.append('printf("weak import %d\\n", rmaybe == (char *)abs);')
    if r.random() < 0.3:
        s += ['.text', '.p2align 2', '.no_dead_strip _rare_unused', '_rare_unused:', '  .data_region jt32',
              '  .long 1, 2', '  .end_data_region', '  ret']
    if r.random() < 0.3:
        s += ['.section __DATA,__offsets', '.p2align 2', '.globl _roff', '_roff: .long _rare_global - _roff']
        c.append('extern int roff;')
        checks.append('printf("offset %d\\n", (char *)&roff + roff == (char *)rare_global);')
    if r.random() < 0.2:
        # Messages, which are linked but never sent.
        s += ['.text', '.p2align 2', '.globl _raSend', '_raSend:']
        s += ['  %s "_objc_msgSend$%s"' % ('b' if arm else 'jmp', x) for x in ('count', 'at:put:', 'count')]
        c.append('int raSend(void);')
        checks.append('if (!raSend) puts("no messages");')
        if r.random() < 0.5:
            s += ['.section __TEXT,__objc_methname,cstring_literals', 'L_count: .asciz "count"',
                  '.section __DATA,__objc_selrefs,literal_pointers,no_dead_strip', '.p2align 3', '  .quad L_count']
    if arm and r.random() < 0.02:
        # Branches past this need a thunk.
        s += ['.text', '.p2align 2', '.globl _raFar', '_raFar: ret', '  .space %#x' % (0x7fff000 + r.randrange(0, 0xff0, 4)),
              '.globl _raFarther', '_raFarther: b _raFar']
        c.append('void raFar(void), raFarther(void);')
        checks.append('raFar(); raFarther(); puts("far");')
    # Data that no symbol starts, and a symbol at the end of a section.
    if r.random() < 0.3:
        s += ['.section __DATA,__ends', '.p2align 3', '  .quad 11', '.globl _rare_end', '_rare_end:']
        address('raEnd', '_rare_end')
    if r.random() < 0.2:
        s += ['.text', '.globl _rare_stop', '_rare_stop:']
    if r.random() < 0.7:
        s.append('.subsections_via_symbols')
    r.shuffle(checks)
    body = ['void checkrare(void) {'] + ['  ' + x for x in checks] + ['}']
    return '\n'.join(s) + '\n', '\n'.join(c + body) + '\n'
