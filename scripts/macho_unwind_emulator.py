"""C++ exception unwinding for scripts/macho_dyld_emulator.py.

Walks frames as libunwind does: a binary search of `__unwind_info` (regular
and compressed pages), the arm64 and x86_64 compact encodings, and the
`__eh_frame` FDE a DWARF-mode encoding names, whose CFA program it runs. The
LSDA of each frame picks the landing pad as `__gxx_personality_v0` does.
What a linker gets wrong here shows as a missing entry, a personality slot
that holds something else, an FDE for another function or a wrong handler.
"""
import struct

ARM64_SAVED = [(0x1, 'x19', 'x20'), (0x2, 'x21', 'x22'), (0x4, 'x23', 'x24'), (0x8, 'x25', 'x26'),
               (0x10, 'x27', 'x28'), (0x100, 'd8', 'd9'), (0x200, 'd10', 'd11'), (0x400, 'd12', 'd13'),
               (0x800, 'd14', 'd15')]
X86_SAVED = [None, 'rbx', 'r12', 'r13', 'r14', 'r15', 'rbp']
ARM64_DWARF = {**{i: 'x%d' % i for i in range(19, 29)}, 29: 'fp', 30: 'lr', 31: 'sp',
               **{64 + i: 'd%d' % i for i in range(8, 16)}}
X86_DWARF = {3: 'rbx', 6: 'fp', 7: 'sp', 12: 'r12', 13: 'r13', 14: 'r14', 15: 'r15', 16: 'lr'}


class UnwindError(Exception):
    pass


def uleb(b, i):
    r = s = 0
    while True:
        c = b[i]
        i += 1
        r |= (c & 0x7f) << s
        s += 7
        if not c & 0x80:
            return r, i


def sleb(b, i):
    start = i
    r, i = uleb(b, i)
    if b[i - 1] & 0x40:
        r -= 1 << 7 * (i - start)
    return r, i


class Unwinder:
    def __init__(self, machine):
        self.m = machine
        self.arm = machine.arch == 'arm64'

    def r32(self, a):
        return struct.unpack('<I', self.m.uc.mem_read(a, 4))[0]

    def section(self, image, name):
        for s in image.sects:
            if s['seg'] == '__TEXT' and s['sect'] == name and s['size']:
                return s['addr'] + image.slide, s['size']
        return None

    def image_of(self, pc):
        for image in self.m.images:
            for s in image.sects:
                if s['flags'] & 0x80000400 and 0 <= pc - s['addr'] - image.slide < s['size']:
                    return image
        raise UnwindError('unwind: pc %#x is in no image' % pc)

    def compact(self, image, pc):
        """(function start, encoding, LSDA address or 0) for `pc`."""
        found = self.section(image, '__unwind_info')
        if not found:
            raise UnwindError('unwind: no __unwind_info')
        at, size = found
        b = bytes(self.m.uc.mem_read(at, size))
        base = image.text_vmaddr + image.slide
        off = pc - base
        _, common, ncommon, pers, npers, index, nindex = struct.unpack_from('<7I', b, 0)
        rows = [struct.unpack_from('<3I', b, index + 12 * i) for i in range(nindex)]
        if [r[0] for r in rows] != sorted(r[0] for r in rows):
            raise UnwindError('unwind: first-level index is unsorted')
        k = max((i for i in range(nindex - 1) if rows[i][0] <= off), default=None)
        if k is None or off >= rows[-1][0]:
            return base, 0, 0
        page = rows[k][1]
        kind, = struct.unpack_from('<I', b, page)
        if kind == 2:
            first, count = struct.unpack_from('<HH', b, page + 4)
            entries = [struct.unpack_from('<II', b, page + first + 8 * i) for i in range(count)]
        elif kind == 3:
            first, count, encodings, nenc = struct.unpack_from('<HHHH', b, page + 4)
            entries = []
            for i in range(count):
                word, = struct.unpack_from('<I', b, page + first + 4 * i)
                n = word >> 24
                if n < ncommon:
                    enc, = struct.unpack_from('<I', b, common + 4 * n)
                elif n - ncommon < nenc:
                    enc, = struct.unpack_from('<I', b, page + encodings + 4 * (n - ncommon))
                else:
                    raise UnwindError('unwind: encoding index out of range')
                entries.append((rows[k][0] + (word & 0xffffff), enc))
        else:
            raise UnwindError('unwind: page kind %d' % kind)
        starts = [e[0] for e in entries]
        if starts != sorted(set(starts)) or starts[0] < rows[k][0] or starts[-1] >= rows[k + 1][0] + (k + 2 == nindex):
            raise UnwindError('unwind: page entries are out of order')
        func, enc = max(e for e in entries if e[0] <= off)
        lsda = 0
        if enc & 0x40000000:
            table = [struct.unpack_from('<II', b, i) for i in range(rows[k][2], rows[k + 1][2], 8)]
            lsda = dict(table).get(func)
            if lsda is None:
                raise UnwindError('unwind: LSDA flag without an LSDA index entry')
            lsda += base
        if enc >> 28 & 3:
            n = (enc >> 28 & 3) - 1
            if n >= npers:
                raise UnwindError('unwind: personality index out of range')
            self.check_personality(base + struct.unpack_from('<I', b, pers + 4 * n)[0])
        elif lsda:
            raise UnwindError('unwind: LSDA without a personality')
        return base + func, enc, lsda

    def check_personality(self, slot):
        if self.m.r64(slot) != self.m.sys_sym('___gxx_personality_v0'):
            raise UnwindError('unwind: personality slot does not hold ___gxx_personality_v0')

    def encoded(self, b, i, at, enc):
        """A DWARF pointer at b[i], whose address is at + i."""
        if enc == 0xff:
            return 0, i
        form = enc & 0xf
        if form == 1:
            v, end = uleb(b, i)
        elif form == 9:
            v, end = sleb(b, i)
        else:
            fmt = {0: 'Q', 2: 'H', 3: 'I', 4: 'Q', 0xa: 'h', 0xb: 'i', 0xc: 'q'}[form]
            v, = struct.unpack_from('<' + fmt, b, i)
            end = i + struct.calcsize(fmt)
        if v and enc & 0x70 == 0x10:
            v += at + i
        if v and enc & 0x80:
            v = self.m.r64(v)
        return v & 0xffffffffffffffff, end

    def fde(self, image, pc, hint):
        found = self.section(image, '__eh_frame')
        if not found:
            raise UnwindError('unwind: DWARF encoding without __eh_frame')
        at, size = found
        b = bytes(self.m.uc.mem_read(at, size))
        got = self.read_fde(b, at, hint) if hint else None
        if hint and (not got or not got['start'] <= pc < got['end']):
            raise UnwindError('unwind: the FDE a compact encoding names does not cover its function')
        i = 0
        while not got and i + 4 <= size:
            length, = struct.unpack_from('<I', b, i)
            if length and struct.unpack_from('<I', b, i + 4)[0]:
                candidate = self.read_fde(b, at, i)
                if candidate['start'] <= pc < candidate['end']:
                    got = candidate
            i += 4 + length
        if not got:
            raise UnwindError('unwind: no FDE covers pc')
        return got

    def read_fde(self, b, at, i):
        length, cie_distance = struct.unpack_from('<II', b, i)
        if not length or not cie_distance:
            raise UnwindError('unwind: not an FDE')
        end, c = i + 4 + length, i + 4 - cie_distance
        cie_end = c + 4 + struct.unpack_from('<I', b, c)[0]
        if struct.unpack_from('<I', b, c + 4)[0]:
            raise UnwindError('unwind: FDE does not name a CIE')
        z = b.index(b'\0', c + 9)
        aug, p = b[c + 9:z].decode('latin1'), z + 1
        code, p = uleb(b, p)
        data, p = sleb(b, p)
        ra, p = uleb(b, p)
        enc, lsda_enc = 0, 0xff
        if aug.startswith('z'):
            n, p = uleb(b, p)
            rules = p + n
            for ch in aug[1:]:
                if ch == 'P':
                    e = b[p]
                    slot = self.encoded(b, p + 1, at, e & 0x7f)[0]
                    self.check_personality(slot)
                    p = self.encoded(b, p + 1, at, e & 0x7f)[1]
                elif ch == 'L':
                    lsda_enc = b[p]
                    p += 1
                elif ch == 'R':
                    enc = b[p]
                    p += 1
            p = rules
        start, j = self.encoded(b, i + 8, at, enc)
        span, j = self.encoded(b, j, at, enc & 0xf)
        n, j = uleb(b, j)
        lsda = self.encoded(b, j, at, lsda_enc)[0] if n else 0
        return dict(start=start, end=start + span, lsda=lsda, code=code, data=data, ra=ra,
                    rules=[b[p:cie_end], b[j + n:end]])

    def dwarf_step(self, fde, regs, pc):
        names = ARM64_DWARF if self.arm else X86_DWARF
        cfa, saved, stack = None, {}, []
        loc = fde['start']
        initial = {}
        for which, b in enumerate(fde['rules']):
            if which:
                initial = dict(saved)
            i = 0
            while i < len(b) and loc <= pc:
                op = b[i]
                i += 1
                low = op & 0x3f
                if op >> 6 == 1:
                    loc += low * fde['code']
                elif op >> 6 == 2:
                    v, i = uleb(b, i)
                    saved[low] = v * fde['data']
                elif op >> 6 == 3:
                    saved.pop(low, None)
                    if low in initial:
                        saved[low] = initial[low]
                elif op == 0:
                    pass
                elif op in (2, 3, 4):
                    n = {2: 1, 3: 2, 4: 4}[op]
                    loc += int.from_bytes(b[i:i + n], 'little') * fde['code']
                    i += n
                elif op == 5:
                    r, i = uleb(b, i)
                    v, i = uleb(b, i)
                    saved[r] = v * fde['data']
                elif op == 0xa:
                    stack.append((cfa, dict(saved)))
                elif op == 0xb:
                    cfa, saved = stack.pop()
                elif op == 0xc:
                    r, i = uleb(b, i)
                    v, i = uleb(b, i)
                    cfa = (r, v)
                elif op == 0xd:
                    r, i = uleb(b, i)
                    cfa = (r, cfa[1])
                elif op == 0xe:
                    v, i = uleb(b, i)
                    cfa = (cfa[0], v)
                elif op == 0x2e:
                    _, i = uleb(b, i)
                else:
                    raise UnwindError('unwind: CFA opcode %#x' % op)
        top = regs[names[cfa[0]]] + cfa[1]
        new = dict(regs, sp=top)
        for r, offset in saved.items():
            if r not in names:
                raise UnwindError('unwind: FDE saves register %d' % r)
            new[names[r]] = self.m.r64(top + offset)
        new['pc'] = new['lr']
        return new

    def compact_step(self, func, enc, regs):
        r64 = self.m.r64
        new = dict(regs)
        mode = enc >> 24 & 0xf
        if self.arm:
            if mode == 4:
                loc = regs['fp'] - 8
                new.update(fp=r64(regs['fp']), pc=r64(regs['fp'] + 8), sp=regs['fp'] + 16)
            elif mode == 2:
                new['sp'] = regs['sp'] + (enc >> 12 & 0xfff) * 16
                loc = new['sp'] - 8
                new['pc'] = regs['lr']
            else:
                raise UnwindError('unwind: compact encoding %#x' % enc)
            for bit, first, second in ARM64_SAVED:
                if enc & bit:
                    new[first], new[second] = r64(loc), r64(loc - 8)
                    loc -= 16
            return new
        if mode == 1:
            loc, regs_bits = regs['fp'] - 8 * (enc >> 16 & 0xff), enc & 0x7fff
            for k in range(5):
                n = regs_bits >> 3 * k & 7
                if n:
                    new[X86_SAVED[n]] = r64(loc + 8 * k)
            new.update(fp=r64(regs['fp']), pc=r64(regs['fp'] + 8), sp=regs['fp'] + 16)
            return new
        if mode not in (2, 3):
            raise UnwindError('unwind: compact encoding %#x' % enc)
        size, count, perm = (enc >> 16 & 0xff) * 8, enc >> 10 & 7, enc & 0x3ff
        if mode == 3:
            size = self.r32(func + (enc >> 16 & 0xff)) + 8 * (enc >> 13 & 7)
        # The saved registers' Lehmer code, most significant digit first.
        radix = {6: [120, 24, 6, 2, 1], 5: [120, 24, 6, 2, 1], 4: [60, 12, 3, 1], 3: [20, 4, 1], 2: [5, 1], 1: [1],
                 0: []}[count]
        digits = []
        for weight in radix:
            digits.append(perm // weight)
            perm %= weight
        if count == 6:
            digits.append(0)
        left = [1, 2, 3, 4, 5, 6]
        order = [left.pop(d) for d in digits]
        loc = regs['sp'] + size - 8 - 8 * count
        for n in order:
            new['fp' if n == 6 else X86_SAVED[n]] = r64(loc)
            loc += 8
        new.update(pc=r64(loc), sp=loc + 8)
        return new

    def catches(self, thrown, wanted):
        vtable = self.m.sys_sym('__ZTVN10__cxxabiv120__si_class_type_infoE') + 16
        while thrown != wanted:
            if self.m.r64(thrown) != vtable:
                return False
            thrown = self.m.r64(thrown + 16)
        return True

    def landing_pad(self, lsda, func, pc, thrown):
        """(landing pad, selector) for the call at `pc`, or None."""
        b = bytes(self.m.uc.mem_read(lsda, 4096 if self.mapped(lsda + 4095) else 4096 - (lsda & 0xfff)))
        i = 1
        start = func
        if b[0] != 0xff:
            start, i = self.encoded(b, i, lsda, b[0])
        types_enc = b[i]
        i += 1
        types = None
        if types_enc != 0xff:
            n, i = uleb(b, i)
            types = i + n
        site_enc = b[i]
        n, i = uleb(b, i + 1)
        actions = i + n
        while i < actions:
            begin, i = self.encoded(b, i, 0, site_enc)
            length, i = self.encoded(b, i, 0, site_enc)
            pad, i = self.encoded(b, i, 0, site_enc)
            action, i = uleb(b, i)
            if not begin <= pc - func < begin + length:
                continue
            if not pad:
                return None
            if not action:
                return start + pad, 0
            cleanup = False
            j = actions + action - 1
            while True:
                kind, k = sleb(b, j)
                step, _ = sleb(b, k)
                if kind == 0:
                    cleanup = True
                elif kind > 0:
                    width = {0: 8, 4: 8, 0xc: 8, 3: 4, 0xb: 4}[types_enc & 0xf]
                    wanted = self.encoded(b, types - kind * width, lsda, types_enc)[0]
                    if not wanted or self.catches(thrown, wanted):
                        return start + pad, kind
                else:
                    raise UnwindError('unwind: exception specification')
                if not step:
                    break
                j = k + step
            return (start + pad, 0) if cleanup else None
        raise UnwindError('unwind: no call site covers the call: terminate')

    def mapped(self, a):
        return any(lo <= a <= hi for lo, hi, _ in self.m.uc.mem_regions())

    def raise_from(self, regs, thrown):
        """The registers at the landing pad, and its selector."""
        for _ in range(500):
            pc = regs['pc'] - 1
            image = self.image_of(pc)
            func, enc, lsda = self.compact(image, pc)
            if not enc & 0x0fffffff:
                raise UnwindError('unwind: no unwind info')
            fde = None
            if enc >> 24 & 0xf == (3 if self.arm else 4):
                fde = self.fde(image, pc, enc & 0xffffff)
                if fde['start'] != func:
                    raise UnwindError('unwind: the FDE and compact entry start at different addresses')
                lsda = lsda or fde['lsda']
            pad = self.landing_pad(lsda, func, pc, thrown) if lsda else None
            if pad:
                return dict(regs, pc=pad[0]), pad[1]
            regs = self.dwarf_step(fde, regs, pc) if fde else self.compact_step(func, enc, regs)
        raise UnwindError('unwind: too many frames')
