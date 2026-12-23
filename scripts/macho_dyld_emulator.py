"""A small dyld for running Mach-O programs on Linux, inside Unicorn.

It maps an arm64 or x86_64 executable and its dylibs, then applies the
fixups as dyld does: chained fixups, or classic rebase, bind, weak and lazy
opcodes. It also coalesces weak definitions through the export tries, sets
up TLV descriptors, unwinds C++ exceptions, and runs initializers, `main`, `atexit` handlers and
terminators. libSystem is a handful of traps (printf, malloc, memcpy,
strcmp, exit and friends) enough for generated test programs; any other
import is an error. The result is a JSON-able dict: `exit`, `out` (stdout)
and `calls`, or `error`.

    python3 scripts/macho_dyld_emulator.py arm64|x86_64 EXE [DYLIB ...]

scripts/difftest-macho-runtime.py runs it over bald's and ld64.lld's links
of generated programs. It needs `unicorn` (pinned there).
"""
import json
import struct
import sys

from unicorn import Uc, UcError, UC_ARCH_ARM64, UC_ARCH_X86, UC_HOOK_CODE, UC_MODE_64, UC_MODE_ARM
from unicorn.arm64_const import (
    UC_CPU_ARM64_MAX,
    UC_ARM64_REG_D8, UC_ARM64_REG_LR, UC_ARM64_REG_PC, UC_ARM64_REG_SP, UC_ARM64_REG_X0, UC_ARM64_REG_X19,
    UC_ARM64_REG_X29,
)
from unicorn.x86_const import (
    UC_X86_REG_R8, UC_X86_REG_R9, UC_X86_REG_R12, UC_X86_REG_R13, UC_X86_REG_R14, UC_X86_REG_R15, UC_X86_REG_RAX,
    UC_X86_REG_RBP, UC_X86_REG_RBX, UC_X86_REG_RCX, UC_X86_REG_RDI,
    UC_X86_REG_RDX, UC_X86_REG_RIP, UC_X86_REG_RSI, UC_X86_REG_RSP, UC_X86_REG_XMM0,
)

from macho_unwind_emulator import UnwindError, Unwinder

CPU_ARM64 = 0x0100000C
CPU_X86_64 = 0x01000007

TRAP_BASE = 0x200000000
DATA_BASE = 0x210000000
HEAP_BASE = 0x220000000
TLS_BASE = 0x230000000
STACK_BASE = 0x240000000
STACK_SIZE = 0x400000

DATA_SYMS = {'___stack_chk_guard': 8, '__objc_empty_cache': 64, '_ext_data_arr': 8192,
             '_OBJC_METACLASS_$_NSObject': 64, '__ZTIi': 64, '__ZTIl': 64, '__ZTIPKc': 64,
             '__ZTVN10__cxxabiv117__class_type_infoE': 64, '__ZTVN10__cxxabiv120__si_class_type_infoE': 64,
             '_errno_tlv': 64}


class EmuError(Exception):
    pass


def uleb(b, i):
    r = 0; s = 0
    while True:
        c = b[i]; i += 1
        r |= (c & 0x7f) << s; s += 7
        if not c & 0x80:
            return r, i


def sleb(b, i):
    r = 0; s = 0
    while True:
        c = b[i]; i += 1
        r |= (c & 0x7f) << s; s += 7
        if not c & 0x80:
            if c & 0x40:
                r -= 1 << s
            return r, i


def cstr(b, i):
    e = b.index(b'\0', i)
    return b[i:e].decode('latin1')


class Image:
    def __init__(self, path, data):
        self.path = path
        self.data = data
        magic, cpu, sub, ft, ncmds, sizeofcmds, flags, _ = struct.unpack_from('<IiiIIIII', data, 0)
        if magic != 0xfeedfacf:
            raise EmuError('bad magic')
        self.cpu = cpu & 0xffffffff
        self.filetype = ft
        self.flags = flags
        self.segs = []
        self.sects = []
        self.dylibs = []
        self.reexports = []
        self.id_name = None
        self.entry = None
        self.chained = None
        self.dyld_info = None
        self.exports_trie = None
        self.symtab = None
        off = 32
        for _ in range(ncmds):
            cmd, sz = struct.unpack_from('<II', data, off)
            if cmd == 0x19:
                name = data[off + 8:off + 24].rstrip(b'\0').decode()
                vmaddr, vmsize, fileoff, filesize, maxp, initp, nsect, fl = struct.unpack_from('<QQQQiiII', data, off + 24)
                seg = dict(name=name, vmaddr=vmaddr, vmsize=vmsize, fileoff=fileoff, filesize=filesize, initprot=initp, maxprot=maxp)
                self.segs.append(seg)
                so = off + 72
                for k in range(nsect):
                    sn = data[so:so + 16].rstrip(b'\0').decode()
                    sg = data[so + 16:so + 32].rstrip(b'\0').decode()
                    addr, size, offset, align, reloff, nreloc, sfl, r1, r2, r3 = struct.unpack_from('<QQIIIIIIII', data, so + 32)
                    self.sects.append(dict(sect=sn, seg=sg, addr=addr, size=size, offset=offset, flags=sfl, r1=r1, r2=r2))
                    so += 80
            elif cmd in (0xc, 0x80000018, 0x80000023, 0x80000018 | 0, 0x8000001f):
                # LC_LOAD_DYLIB, LC_LOAD_WEAK_DYLIB, LC_LAZY_LOAD?, LC_REEXPORT_DYLIB
                no, = struct.unpack_from('<I', data, off + 8)
                self.dylibs.append(cstr(data, off + no))
                if cmd == 0x8000001f:
                    self.reexports.append(cstr(data, off + no))
            elif cmd == 0xd:
                no, = struct.unpack_from('<I', data, off + 8)
                self.id_name = cstr(data, off + no)
            elif cmd == 0x80000028:
                self.entry, = struct.unpack_from('<Q', data, off + 8)
            elif cmd == 0x80000034:
                self.chained = struct.unpack_from('<II', data, off + 8)
            elif cmd == 0x80000033:
                self.exports_trie = struct.unpack_from('<II', data, off + 8)
            elif cmd in (0x22, 0x80000022):
                self.dyld_info = struct.unpack_from('<10I', data, off + 8)
            elif cmd == 0x2:
                self.symtab = struct.unpack_from('<4I', data, off + 8)
            off += sz
        self.text_vmaddr = [s for s in self.segs if s['name'] == '__TEXT'][0]['vmaddr']
        self.slide = 0
        self.exports = {}
        self.parse_exports()

    def parse_exports(self):
        if self.exports_trie:
            o, sz = self.exports_trie
        elif self.dyld_info:
            o, sz = self.dyld_info[8], self.dyld_info[9]
        else:
            return
        if sz == 0:
            return
        trie = self.data[o:o + sz]
        seen = set()

        def walk(node, prefix):
            if node in seen:
                raise EmuError('trie loop')
            seen.add(node)
            i = node
            tsize, i = uleb(trie, i)
            if tsize:
                j = i
                flags, j = uleb(trie, j)
                if flags & 8:
                    ordn, j = uleb(trie, j)
                    self.exports[prefix] = ('reexport', ordn, cstr(trie, j), flags)
                else:
                    addr, j = uleb(trie, j)
                    res = None
                    if flags & 0x10:
                        res, j = uleb(trie, j)
                    self.exports[prefix] = ('addr', addr, res, flags)
            i += tsize
            n = trie[i]; i += 1
            for _ in range(n):
                e = trie.index(b'\0', i)
                edge = trie[i:e].decode('latin1'); i = e + 1
                child, i = uleb(trie, i)
                walk(child, prefix + edge)
        walk(0, '')


class Machine:
    def __init__(self, arch):
        self.arch = arch
        if arch == 'arm64':
            self.uc = Uc(UC_ARCH_ARM64, UC_MODE_ARM)
            # Clang's guards for statics use LDAPR, which the default model lacks.
            self.uc.ctl_set_cpu_model(UC_CPU_ARM64_MAX)
        else:
            self.uc = Uc(UC_ARCH_X86, UC_MODE_64)
        self.images = []
        self.traps = {}       # addr -> name
        self.trapaddr = {}    # name -> addr
        self.ntrap = 0
        self.datasyms = {}
        self.ndata = 0
        self.out = []
        self.calls = []
        self.heap = HEAP_BASE
        self.atexit = []
        self.exit_code = None
        self.tls = {}
        self.ntls = 0
        self.icount = 0
        self.exited = False
        self.running = False
        self.error = None
        self.exceptions = {}  # object -> type_info
        self.caught = []
        self.uc.mem_map(TRAP_BASE, 0x100000)
        fill = (b'\xc0\x03\x5f\xd6' if arch == 'arm64' else b'\xc3' * 4) * (0x100000 // 4)
        self.uc.mem_write(TRAP_BASE, fill)
        self.uc.mem_map(DATA_BASE, 0x1000000)
        self.uc.mem_map(HEAP_BASE, 0x4000000)
        self.uc.mem_map(TLS_BASE, 0x1000000)
        self.uc.mem_map(STACK_BASE, STACK_SIZE)
        self.uc.hook_add(UC_HOOK_CODE, self.on_trap, begin=TRAP_BASE, end=TRAP_BASE + 0x100000 - 1)
        self.ret_trap = self.trap('<return>')

    # ---------- memory helpers
    def r64(self, a):
        return struct.unpack('<Q', self.uc.mem_read(a, 8))[0]

    def w64(self, a, v):
        self.uc.mem_write(a, struct.pack('<Q', v & 0xffffffffffffffff))

    def rstr(self, a, maxn=100000):
        out = bytearray()
        while len(out) < maxn:
            chunk = bytes(self.uc.mem_read(a + len(out), 64))
            z = chunk.find(b'\0')
            if z >= 0:
                out += chunk[:z]
                return bytes(out)
            out += chunk
        raise EmuError('unterminated string')

    def trap(self, name):
        if name in self.trapaddr:
            return self.trapaddr[name]
        a = TRAP_BASE + 16 * self.ntrap
        self.ntrap += 1
        self.traps[a] = name
        self.trapaddr[name] = a
        return a

    def datasym(self, name):
        if name in self.datasyms:
            return self.datasyms[name]
        sz = DATA_SYMS[name]
        a = DATA_BASE + self.ndata
        self.ndata += (sz + 0xff) & ~0xff
        if name == '_ext_data_arr':
            self.uc.mem_write(a, b''.join(struct.pack('<I', (i * 7 + 3) & 0xffffffff) for i in range(sz // 4)))
        elif name == '___stack_chk_guard':
            self.w64(a, 0x1234567890abcdef)
        self.datasyms[name] = a
        return a

    # ---------- loading
    def load(self, path, base=None):
        img = Image(path, open(path, 'rb').read())
        want = CPU_ARM64 if self.arch == 'arm64' else CPU_X86_64
        if img.cpu != want:
            raise EmuError('cpu mismatch')
        lo = min(s['vmaddr'] for s in img.segs if s['initprot'] != 0 or s['filesize'])
        if base is None:
            img.slide = 0x4000000 if (img.flags & 0x200000) else 0  # slide PIE exe
        else:
            img.slide = base - lo
        for s in img.segs:
            if s['vmsize'] == 0 or (s['initprot'] == 0 and s['maxprot'] == 0 and s['filesize'] == 0):
                continue
            a = s['vmaddr'] + img.slide
            sz = (s['vmsize'] + 0xfff) & ~0xfff
            if a & 0xfff:
                raise EmuError('unaligned seg')
            self.uc.mem_map(a, sz)
            if s['filesize']:
                self.uc.mem_write(a, img.data[s['fileoff']:s['fileoff'] + min(s['filesize'], s['vmsize'])])
        self.images.append(img)
        return img

    def img_for_ordinal(self, img, ordn):
        if ordn == 0:
            return img
        if ordn == -1:
            return self.images[0]
        if ordn < 0:
            return None
        name = img.dylibs[ordn - 1]
        for im in self.images:
            if im.id_name == name:
                return im
        return 'system'

    def lookup_in(self, im, name, depth=0):
        e = im.exports.get(name)
        if e is None:
            if depth > 8:
                return None
            for rn in im.reexports:
                tgt = [x for x in self.images if x.id_name == rn]
                if tgt:
                    v = self.lookup_in(tgt[0], name, depth + 1)
                    if v is not None:
                        return v
                elif 'libSystem' in rn:
                    return self.sys_sym(name)
            return None
        if e[0] == 'reexport':
            tgt = self.img_for_ordinal(im, e[1])
            nm = e[2] or name
            if tgt == 'system':
                return self.sys_sym(nm)
            return self.lookup_in(tgt, nm, depth + 1)
        kind = e[3] & 3
        if kind == 2:
            return e[1]
        if e[3] & 0x10:
            if self.running:
                raise EmuError('lazy binding to a resolver is unsupported')
            return self.call(e[2] + im.text_vmaddr + im.slide)
        return e[1] + im.text_vmaddr + im.slide

    def sys_sym(self, name):
        if name in DATA_SYMS:
            return self.datasym(name)
        return self.trap(name)

    def resolve(self, img, ordn, name, weak_import=False):
        if ordn == -3:
            return self.weak_lookup(name)
        if ordn == -2:
            for im in self.images:
                v = self.lookup_in(im, name)
                if v is not None:
                    return v
            return self.sys_sym(name)
        tgt = self.img_for_ordinal(img, ordn)
        if tgt == 'system':
            return self.sys_sym(name)
        v = self.lookup_in(tgt, name)
        if v is None:
            if weak_import:
                return 0
            raise EmuError('unresolved %s in %s' % (name, tgt.path))
        return v

    def weak_lookup(self, name):
        cands = []
        for im in self.images:
            e = im.exports.get(name)
            if e is not None:
                cands.append((im, e))
        for im, e in cands:
            if e[0] == 'addr' and not (e[3] & 4):
                return self.lookup_in(im, name)
        if cands:
            return self.lookup_in(cands[0][0], name)
        return self.sys_sym(name)

    def seg_addr(self, img, segidx, off):
        return img.segs[segidx]['vmaddr'] + img.slide + off

    def apply_chained(self, img):
        o, sz = img.chained
        d = img.data[o:o + sz]
        ver, starts_off, imports_off, symbols_off, nimports, ifmt, sfmt = struct.unpack_from('<7I', d, 0)
        if sfmt != 0:
            raise EmuError('compressed symbols')
        imports = []
        for k in range(nimports):
            if ifmt == 1:
                v, = struct.unpack_from('<I', d, imports_off + 4 * k)
                lo = v & 0xff; lo = lo - 256 if lo > 0xf0 else lo
                wi = (v >> 8) & 1; no = v >> 9; add = 0
            elif ifmt == 2:
                v, add = struct.unpack_from('<Ii', d, imports_off + 8 * k)
                lo = v & 0xff; lo = lo - 256 if lo > 0xf0 else lo
                wi = (v >> 8) & 1; no = v >> 9
            elif ifmt == 3:
                v, add = struct.unpack_from('<Qq', d, imports_off + 16 * k)
                lo = v & 0xffff; lo = lo - 65536 if lo > 0xfff0 else lo
                wi = (v >> 16) & 1; no = v >> 32
            else:
                raise EmuError('import fmt %d' % ifmt)
            name = cstr(d, symbols_off + no)
            imports.append((lo, name, wi, add))
        resolved = [self.resolve(img, lo, nm, wi) for (lo, nm, wi, add) in imports]
        segcount, = struct.unpack_from('<I', d, starts_off)
        base = img.text_vmaddr + img.slide
        for si in range(segcount):
            so, = struct.unpack_from('<I', d, starts_off + 4 + 4 * si)
            if so == 0:
                continue
            p = starts_off + so
            ssize, psize, pfmt, segoff, maxvalid, pcount = struct.unpack_from('<IHHQIH', d, p)
            if pfmt not in (2, 6):
                raise EmuError('ptr fmt %d' % pfmt)
            for pi in range(pcount):
                st, = struct.unpack_from('<H', d, p + 22 + 2 * pi)
                if st == 0xffff:
                    continue
                if st & 0x8000:
                    raise EmuError('multi starts')
                a = base + segoff + pi * psize + st
                while True:
                    v = self.r64(a)
                    nxt = (v >> 51) & 0xfff
                    if v >> 63:
                        ordn = v & 0xffffff
                        add = (v >> 24) & 0xff
                        if ordn >= len(imports):
                            raise EmuError('bad bind ordinal')
                        val = resolved[ordn] + imports[ordn][3] + add
                        # sign-extended addend? keep 64-bit
                    else:
                        tgt = v & 0xfffffffff
                        high8 = (v >> 36) & 0xff
                        if pfmt == 2:
                            val = (tgt + img.slide) | (high8 << 56)
                        else:
                            val = (tgt + base) | (high8 << 56)
                    self.w64(a, val)
                    if nxt == 0:
                        break
                    a += nxt * 4

    def apply_rebase_opcodes(self, img, b):
        i = 0; typ = 0; seg = 0; off = 0
        while i < len(b):
            c = b[i]; i += 1
            op = c & 0xf0; imm = c & 0xf
            if op == 0x00:
                break
            elif op == 0x10:
                typ = imm
            elif op == 0x20:
                seg = imm; off, i = uleb(b, i)
            elif op == 0x30:
                x, i = uleb(b, i); off += x
            elif op == 0x40:
                off += imm * 8
            elif op in (0x50, 0x60, 0x70, 0x80):
                if op == 0x50:
                    cnt = imm; skip = 0
                elif op == 0x60:
                    cnt, i = uleb(b, i); skip = 0
                elif op == 0x70:
                    cnt = 1; skip, i = uleb(b, i)
                else:
                    cnt, i = uleb(b, i); skip, i = uleb(b, i)
                for _ in range(cnt):
                    a = self.seg_addr(img, seg, off)
                    if typ != 1:
                        raise EmuError('rebase type %d' % typ)
                    self.w64(a, self.r64(a) + img.slide)
                    off += 8 + skip
            else:
                raise EmuError('rebase op %x' % op)

    def run_bind_opcodes(self, img, b, start=0, lazy=False, weak=False, cb=None):
        i = start; ordn = 0; name = None; flags = 0; typ = 1; add = 0; seg = 0; off = 0
        while i < len(b):
            c = b[i]; i += 1
            op = c & 0xf0; imm = c & 0xf
            if op == 0x00:
                if lazy:
                    if cb is not None:
                        return
                    continue
                if weak or True:
                    # DONE ends non-lazy
                    return
            elif op == 0x10:
                ordn = imm
            elif op == 0x20:
                ordn, i = uleb(b, i)
            elif op == 0x30:
                ordn = imm - 16 if imm else 0
            elif op == 0x40:
                flags = imm
                e = b.index(b'\0', i); name = b[i:e].decode('latin1'); i = e + 1
                if weak and (flags & 8):
                    continue
            elif op == 0x50:
                typ = imm
            elif op == 0x60:
                add, i = sleb(b, i)
            elif op == 0x70:
                seg = imm; off, i = uleb(b, i)
            elif op == 0x80:
                x, i = uleb(b, i); off = (off + x) & 0xffffffffffffffff
            elif op in (0x90, 0xa0, 0xb0, 0xc0):
                if op == 0xc0:
                    cnt, i = uleb(b, i); skip, i = uleb(b, i)
                else:
                    cnt = 1; skip = 0
                for _ in range(cnt):
                    self.do_bind(img, seg, off, ordn, name, flags, typ, add, weak, cb)
                    off += 8 + skip
                if op == 0xa0:
                    x, i = uleb(b, i); off += x
                elif op == 0xb0:
                    off += imm * 8
                if lazy and cb is not None:
                    pass
            else:
                raise EmuError('bind op %x' % op)

    def do_bind(self, img, seg, off, ordn, name, flags, typ, add, weak, cb):
        a = self.seg_addr(img, seg, off)
        if weak:
            if flags & 8:
                return
            val = self.weak_lookup(name)
        else:
            val = self.resolve(img, ordn, name, bool(flags & 1))
        val += add
        if typ == 1:
            self.w64(a, val)
        else:
            raise EmuError('bind type %d' % typ)
        if cb is not None:
            cb(a, val)

    def apply_fixups(self, img):
        if img.chained:
            self.apply_chained(img)
        if img.dyld_info:
            ro, rs, bo, bs, wo, ws, lo, ls, eo, es = img.dyld_info
            d = img.data
            if rs:
                self.apply_rebase_opcodes(img, d[ro:ro + rs])
            if bs:
                self.run_bind_opcodes(img, d[bo:bo + bs])
            img.lazy = d[lo:lo + ls]

    def apply_weak(self, img):
        if img.dyld_info and img.dyld_info[5]:
            wo, ws = img.dyld_info[4], img.dyld_info[5]
            self.run_bind_opcodes(img, img.data[wo:wo + ws], weak=True)

    # ---------- execution
    def regs(self):
        if self.arch == 'arm64':
            return [UC_ARM64_REG_X0 + i for i in range(8)]
        return [UC_X86_REG_RDI, UC_X86_REG_RSI, UC_X86_REG_RDX, UC_X86_REG_RCX, UC_X86_REG_R8, UC_X86_REG_R9]

    def arg(self, n):
        return self.uc.reg_read(self.regs()[n])

    def setret(self, v):
        self.uc.reg_write(UC_ARM64_REG_X0 if self.arch == 'arm64' else UC_X86_REG_RAX, v & 0xffffffffffffffff)

    def sp(self):
        return self.uc.reg_read(UC_ARM64_REG_SP if self.arch == 'arm64' else UC_X86_REG_RSP)

    def varargs(self, nfixed):
        st = {'gp': nfixed, 'fp': 0, 'k': 0}
        if self.arch == 'arm64':
            sp = self.sp()
            def nxt(kind='i'):
                v = self.r64(sp + 8 * st['k']); st['k'] += 1
                return v
            return nxt
        regs = self.regs()
        sp = self.sp() + 8
        def nxt(kind='i'):
            if kind == 'f':
                if st['fp'] < 8:
                    v = self.uc.reg_read(UC_X86_REG_XMM0 + st['fp']); st['fp'] += 1
                    return v & 0xffffffffffffffff
            elif st['gp'] < 6:
                v = self.uc.reg_read(regs[st['gp']]); st['gp'] += 1
                return v
            v = self.r64(sp + 8 * st['k']); st['k'] += 1
            return v
        return nxt

    def format(self, fmt, nfixed):
        nxt = self.varargs(nfixed)
        out = []
        i = 0
        while i < len(fmt):
            ch = fmt[i]
            if ch != '%':
                out.append(ch); i += 1; continue
            j = i + 1
            while fmt[j] in '-+ #0':
                j += 1
            while fmt[j].isdigit():
                j += 1
            prec = None
            if fmt[j] == '.':
                j += 1
                if fmt[j] == '*':
                    v = nxt() & 0xffffffff
                    prec = v - (1 << 32) if v >> 31 else v
                    fmt = fmt[:j] + str(max(prec, 0)) + fmt[j + 1:]
                while fmt[j].isdigit():
                    j += 1
            ln = ''
            while fmt[j] in 'hlzjt':
                ln += fmt[j]; j += 1
            conv = fmt[j]
            spec = fmt[i:j + 1]
            pyspec = fmt[i:j - len(ln)] if ln else fmt[i:j]
            if conv == '%':
                out.append('%')
            elif conv in 'diuxXoc':
                v = nxt()
                if ln in ('l', 'll', 'z', 'j', 't'):
                    bits = 64
                elif ln == 'h':
                    bits = 16
                elif ln == 'hh':
                    bits = 8
                else:
                    bits = 32
                v &= (1 << bits) - 1
                if conv in 'di' and v >> (bits - 1):
                    v -= 1 << bits
                if conv == 'u':
                    out.append((pyspec + 'd') % v)
                elif conv == 'c':
                    out.append(chr(v & 0xff))
                else:
                    out.append((pyspec + conv) % v)
            elif conv == 's':
                a = nxt()
                if prec is not None:
                    out.append(bytes(self.uc.mem_read(a, max(prec, 0))).split(b'\0')[0].decode('latin1'))
                else:
                    out.append((pyspec + 's') % self.rstr(a).decode('latin1'))
            elif conv == 'p':
                out.append('0x%x' % nxt())
            elif conv in 'fgeFG':
                v = nxt('f')
                out.append((pyspec + conv) % struct.unpack('<d', struct.pack('<Q', v))[0])
            else:
                raise EmuError('fmt %r' % spec)
            i = j + 1
        return ''.join(out)

    def malloc(self, n):
        a = self.heap
        self.heap += (n + 31) & ~15
        if self.heap > HEAP_BASE + 0x4000000:
            raise EmuError('oom')
        return a

    def on_trap(self, uc, addr, size, _):
        name = self.traps.get(addr)
        if name is None:
            return
        try:
            self.handle(name)
        except EmuError as e:
            self.error = str(e); uc.emu_stop()
        except UcError as e:
            self.error = 'trap %s: %s' % (name, e); uc.emu_stop()

    def handle(self, name):
        a = self.arg
        if name == '<return>':
            self.uc.emu_stop(); return
        if name == '_printf':
            s = self.format(self.rstr(a(0)).decode('latin1'), 1)
            self.out.append(s); self.setret(len(s))
        elif name in ('_sprintf',):
            s = self.format(self.rstr(a(1)).decode('latin1'), 2)
            self.uc.mem_write(a(0), s.encode('latin1') + b'\0'); self.setret(len(s))
        elif name == '_puts':
            self.out.append(self.rstr(a(0)).decode('latin1') + '\n'); self.setret(1)
        elif name == '_putchar':
            self.out.append(chr(a(0) & 0xff)); self.setret(a(0) & 0xff)
        elif name == '_write':
            self.out.append(bytes(self.uc.mem_read(a(1), a(2))).decode('latin1')); self.setret(a(2))
        elif name in ('_malloc', '__Znwm'):
            self.setret(self.malloc(a(0)))
        elif name == '_calloc':
            n = a(0) * a(1); p = self.malloc(n); self.uc.mem_write(p, b'\0' * n); self.setret(p)
        elif name in ('_free', '__ZdlPv', '__ZdlPvm'):
            pass
        elif name in ('_memcpy', '_memmove'):
            n = a(2)
            self.uc.mem_write(a(0), bytes(self.uc.mem_read(a(1), n))); self.setret(a(0))
        elif name == '_memset':
            self.uc.mem_write(a(0), bytes([a(1) & 0xff]) * a(2)); self.setret(a(0))
        elif name in ('_bzero', '___bzero'):
            self.uc.mem_write(a(0), b'\0' * a(1))
        elif name == '_strlen':
            self.setret(len(self.rstr(a(0))))
        elif name == '_strcpy':
            s = self.rstr(a(1)); self.uc.mem_write(a(0), s + b'\0'); self.setret(a(0))
        elif name == '_strcmp':
            x = self.rstr(a(0)); y = self.rstr(a(1))
            k = 0
            while k < len(x) and k < len(y) and x[k] == y[k]:
                k += 1
            cx = x[k] if k < len(x) else 0; cy = y[k] if k < len(y) else 0
            self.setret(cx - cy)
        elif name == '_abs':
            v = a(0) & 0xffffffff; v = v - (1 << 32) if v >> 31 else v; self.setret(abs(v))
        elif name in ('___cxa_atexit',):
            self.atexit.append((a(0), a(1))); self.setret(0)
        elif name == '_atexit':
            self.atexit.append((a(0), None)); self.setret(0)
        elif name == '_exit':
            self.exit_code = a(0) & 0xff; self.calls.append('exit'); self.uc.emu_stop(); self.exited = True
        elif name == '_abort':
            raise EmuError('abort called')
        elif name == '___stack_chk_fail':
            raise EmuError('stack_chk_fail')
        elif name == '___chkstk_darwin':
            pass
        elif name == '__tlv_bootstrap':
            self.tlv(a(0))
        elif name == '___cxa_allocate_exception':
            self.setret(self.malloc(a(0)))
        elif name == '___cxa_free_exception':
            pass
        elif name == '___cxa_throw':
            self.exceptions[a(0)] = a(1)
            self.throw(a(0))
        elif name == '__Unwind_Resume':
            self.throw(a(0))
        elif name == '___cxa_rethrow':
            self.throw(self.caught[-1])
        elif name == '___cxa_begin_catch':
            self.caught.append(a(0)); self.setret(a(0))
        elif name == '___cxa_end_catch':
            self.caught.pop()
        elif name == '___cxa_guard_acquire':
            # One thread, so only a finished variable needs no work.
            self.setret(0 if self.uc.mem_read(a(0), 1)[0] else 1)
        elif name == '___cxa_guard_release':
            self.uc.mem_write(a(0), b'\1')
        elif name == '__ZSt9terminatev':
            raise EmuError('terminate called')
        elif name == 'dyld_stub_binder':
            self.stub_binder()
        else:
            raise EmuError('call to unimplemented import %s' % name)
        if name not in ('<return>', '___chkstk_darwin', 'dyld_stub_binder', '__tlv_bootstrap'):
            self.calls.append(name)

    def tlv(self, desc):
        for im in self.images:
            for s in im.segs:
                lo = s['vmaddr'] + im.slide
                if lo <= desc < lo + s['vmsize']:
                    break
            else:
                continue
            break
        else:
            raise EmuError('tlv desc not in image')
        key = id(im)
        if key not in self.tls:
            ts = [s for s in im.sects if (s['flags'] & 0xff) in (0x11, 0x12)]
            if not ts:
                raise EmuError('no tlv template')
            st = min(s['addr'] for s in ts); en = max(s['addr'] + s['size'] for s in ts)
            buf = bytearray(en - st)
            for s in ts:
                if (s['flags'] & 0xff) == 0x11:
                    buf[s['addr'] - st:s['addr'] - st + s['size']] = self.uc.mem_read(s['addr'] + im.slide, s['size'])
            a = TLS_BASE + self.ntls
            self.ntls += (len(buf) + 0xff) & ~0xff
            self.uc.mem_write(a, bytes(buf))
            self.tls[key] = (a, len(buf))
        a, n = self.tls[key]
        off = self.r64(desc + 16)
        if off >= n:
            raise EmuError('tlv offset out of range')
        self.setret(a + off)

    def unwind_registers(self):
        if self.arch == 'arm64':
            saved = {'x%d' % n: UC_ARM64_REG_X19 + n - 19 for n in range(19, 29)}
            saved.update({'d%d' % n: UC_ARM64_REG_D8 + n - 8 for n in range(8, 16)})
            return dict(saved, fp=UC_ARM64_REG_X29, sp=UC_ARM64_REG_SP, pc=UC_ARM64_REG_PC, lr=UC_ARM64_REG_LR)
        return dict(rbx=UC_X86_REG_RBX, r12=UC_X86_REG_R12, r13=UC_X86_REG_R13, r14=UC_X86_REG_R14, r15=UC_X86_REG_R15,
                    fp=UC_X86_REG_RBP, sp=UC_X86_REG_RSP, pc=UC_X86_REG_RIP)

    def throw(self, obj):
        """Unwind from the trap's caller to the frame that takes `obj`."""
        ids = self.unwind_registers()
        regs = {name: self.uc.reg_read(reg) for name, reg in ids.items()}
        if self.arch == 'arm64':
            regs['pc'] = regs['lr']
        else:
            regs['lr'] = regs['pc'] = self.r64(regs['sp'])
            regs['sp'] += 8
        try:
            regs, selector = Unwinder(self).raise_from(regs, self.exceptions[obj])
        except UnwindError as e:
            raise EmuError(str(e))
        for name, reg in ids.items():
            self.uc.reg_write(reg, regs[name])
        if self.arch == 'arm64':
            self.uc.reg_write(UC_ARM64_REG_X0, obj)
            self.uc.reg_write(UC_ARM64_REG_X0 + 1, selector)
        else:
            self.uc.reg_write(UC_X86_REG_RAX, obj)
            self.uc.reg_write(UC_X86_REG_RDX, selector)

    def stub_binder(self):
        sp = self.sp()
        if self.arch == 'arm64':
            lazyoff = self.r64(sp) & 0xffffffff
            cache = self.r64(sp + 8)
            newsp = sp + 16
        else:
            cache = self.r64(sp)
            lazyoff = self.r64(sp + 8) & 0xffffffff
            newsp = sp + 16
        im = None
        for x in self.images:
            if getattr(x, 'lazy', None) is not None:
                for s in x.segs:
                    lo = s['vmaddr'] + x.slide
                    if lo <= cache < lo + s['vmsize']:
                        im = x
        if im is None:
            raise EmuError('stub binder: dyld_private not in image')
        res = []
        self.run_bind_opcodes(im, im.lazy, start=lazyoff, lazy=True, cb=lambda a, v: res.append((a, v)))
        if len(res) != 1:
            raise EmuError('lazy bind produced %d binds' % len(res))
        self.calls.append('lazy:' + str(lazyoff))
        self.calls.pop()
        if self.arch == 'arm64':
            self.uc.reg_write(UC_ARM64_REG_SP, newsp)
            self.uc.reg_write(UC_ARM64_REG_PC, res[0][1])
        else:
            self.uc.reg_write(UC_X86_REG_RSP, newsp)
            self.uc.reg_write(UC_X86_REG_RIP, res[0][1])

    def call(self, fn, args=(), limit=20000000):
        sp = STACK_BASE + STACK_SIZE - 0x1000
        sp &= ~0xf
        if self.arch == 'arm64':
            for i, v in enumerate(args):
                self.uc.reg_write(UC_ARM64_REG_X0 + i, v)
            self.uc.reg_write(UC_ARM64_REG_SP, sp)
            self.uc.reg_write(UC_ARM64_REG_LR, self.ret_trap)
            self.uc.reg_write(UC_ARM64_REG_X29, 0)
        else:
            for i, v in enumerate(args):
                self.uc.reg_write(self.regs()[i], v)
            sp -= 8
            self.w64(sp, self.ret_trap)
            self.uc.reg_write(UC_X86_REG_RSP, sp)
            self.uc.reg_write(UC_X86_REG_RBP, 0)
        self.error = None
        self.exited = False
        self.running = True
        try:
            self.uc.emu_start(fn, 0xffffffffffffffff, count=limit)
        except UcError as e:
            pc = self.uc.reg_read(UC_ARM64_REG_PC if self.arch == 'arm64' else UC_X86_REG_RIP)
            raise EmuError('fault %s at pc=%x' % (e, pc))
        finally:
            self.running = False
        if self.error:
            raise EmuError(self.error)
        pc = self.uc.reg_read(UC_ARM64_REG_PC if self.arch == 'arm64' else UC_X86_REG_RIP)
        if not self.exited and pc != self.ret_trap:
            raise EmuError('instruction limit / stopped at pc=%x' % pc)
        return self.uc.reg_read(UC_ARM64_REG_X0 if self.arch == 'arm64' else UC_X86_REG_RAX)


def initializers(m, img):
    fns = []
    for s in img.sects:
        t = s['flags'] & 0xff
        if t == 0x9:
            for k in range(s['size'] // 8):
                fns.append(m.r64(s['addr'] + img.slide + 8 * k))
        elif t == 0x16:
            for k in range(s['size'] // 4):
                off = struct.unpack('<I', m.uc.mem_read(s['addr'] + img.slide + 4 * k, 4))[0]
                fns.append(img.text_vmaddr + img.slide + off)
    return fns


def run(arch, exe, dylibs=()):
    m = Machine(arch)
    res = {}
    try:
        ex = m.load(exe)
        base = 0x300000000
        for d in dylibs:
            m.load(d, base); base += 0x100000000
        # Libraries first, since binding to a symbol with a resolver calls it.
        for im in reversed(m.images):
            m.apply_fixups(im)
        for im in m.images:
            m.apply_weak(im)
        # initializers: dylibs first (dependency order), then exe
        for im in m.images[1:] + m.images[:1]:
            for f in initializers(m, im):
                if m.exited:
                    break
                m.call(f, (0, 0, 0, 0, 0))
        if not m.exited:
            if ex.entry is None:
                raise EmuError('no LC_MAIN')
            rv = m.call(ex.text_vmaddr + ex.slide + ex.entry, (0, 0, 0, 0))
            if not m.exited:
                m.exit_code = rv & 0xff
            # Both `exit` and returning from `main` run the handlers.
            status = m.exit_code
            while m.atexit:
                f, arg = m.atexit.pop()
                m.call(f, (arg or 0,))
            for im in m.images:
                for sct in im.sects:
                    if (sct['flags'] & 0xff) == 0xa:
                        for k in reversed(range(sct['size'] // 8)):
                            m.call(m.r64(sct['addr'] + im.slide + 8 * k), ())
            m.exit_code = status
        res['exit'] = m.exit_code
    except EmuError as e:
        res['error'] = str(e)
    except Exception as e:
        res['error'] = 'emu-exc %s: %s' % (type(e).__name__, e)
    if res.get('error', '').startswith('instruction limit'):
        return {'error': 'instruction limit'}
    res['out'] = ''.join(m.out)
    res['calls'] = m.calls
    return res


if __name__ == '__main__':
    if len(sys.argv) < 3 or sys.argv[1] not in ('arm64', 'x86_64'):
        sys.exit('usage: macho_dyld_emulator.py arm64|x86_64 EXE [DYLIB ...]')
    print(json.dumps(run(sys.argv[1], sys.argv[2], sys.argv[3:])))
