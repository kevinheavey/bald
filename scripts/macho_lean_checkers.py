"""Run the Lean checkers on finished Mach-O images, for the Mach-O fuzzers.

`Checkers(DIR)` takes the directory with `MachoLinkImageMain` and
`MachoLinkRuntimeMain`. Build them with

    export LEAN_PATH=DIR
    (cd verification && python3 ../scripts/compile-lean.py --deps \
        --exe MachoLinkImageMain --exe MachoLinkRuntimeMain MachoLinkImage MachoLinkRuntime)

`refusals` says what is wrong with an image alone. `differences` compares
what two linkers' images tell dyld, apart from addresses and order.
"""
import bisect
import os
import re
import subprocess

# Differences that do not matter to a program:
# - ld64.lld always names dyld_stub_binder, and binds functions lazily for
#   older systems. Bald binds them at load.
# - ld64.lld relaxes loads of an image's own thread-locals and merges
#   literals of all sizes into `__literals`.
# - ld64.lld ignores `-stack_size`.
# - ld64.lld names what only a discarded copy of a weak definition used.
# - ld64.lld keeps eight bytes of `__data` for dyld's helper, which can be
#   all of `__DATA`.
# - Bald looks an image's own common symbols up at run time for flat lookup,
#   as ld64 does (clanker-docs/compatibility.md).
# - ld64.lld exports common symbols that an export list leaves out.
# - ld64.lld re-exports a library's name from programs too.
# - Bald uses chained fixups, and with them initializer offsets, from an
#   older system on.
# - Bald gives a dylib without code an empty `__text`, and drops all of
#   `__cstring` if nothing uses it.
# - The attributes of `__eh_frame` are for linkers.
SECTIONS = {'__code', '__la_symbol_ptr', '__stub_helper', '__thread_ptrs', '__literal4', '__literal8', '__literal16', '__literals',
            '__text', '__cstring', '__init_offsets', '__mod_init_func'}
KINDS = ('image', 'exports', 'undefined', 'binds', 'defined', 'sections')
# The largest image, in bytes, whose runtime tables are checked. It takes a
# second to hash 700 KiB.
LARGEST = 4 << 20
BINDER = 'dyld_stub_binder'
ATTRIBUTES = 0x68000000


def readable(path):
    """Whether a file is of a kind that the checkers read: a 64-bit program,
    dylib or bundle."""
    with open(path, 'rb') as f:
        head = f.read(16)
    return head[:4] == b'\xcf\xfa\xed\xfe' and int.from_bytes(head[12:], 'little') in (2, 6, 8)


class Checkers:
    def __init__(self, directory):
        self.image = os.path.join(os.path.abspath(directory), 'MachoLinkImageMain')
        self.runtime = os.path.join(os.path.abspath(directory), 'MachoLinkRuntimeMain')
        for path in (self.image, self.runtime):
            if not os.access(path, os.X_OK):
                raise SystemExit(f'{path} is missing; scripts/macho_lean_checkers.py says how to build it')

    def refusals(self, path):
        """What each checker has against an image, without its path."""
        found = []
        commands = [[self.image, path]]
        if os.path.getsize(path) <= LARGEST:
            commands.append([self.runtime, path])
        for command in commands:
            p = subprocess.run(command, capture_output=True, text=True, timeout=120)
            if p.returncode or p.stderr:
                found.append((p.stderr.strip().splitlines() or [f'exit status {p.returncode}'])[-1]
                             .removeprefix(f'{path}: '))
        return found

    def view(self, path):
        """What dyld finds in an image: a set of facts for each kind. `places`,
        `slots` and `at` are for `leads`, and `tables` for `chained`."""
        p = subprocess.run([self.image, '--dump', path], capture_output=True, text=True, timeout=120)
        if not p.stdout:
            return None
        # Name dylibs of either linker alike.
        rows = [re.sub(r'(bald|lld)(?=\.dylib\b)', '', line).split('\t') for line in p.stdout.splitlines()]
        view = {kind: set() for kind in (*KINDS, 'words')}
        places, slots, sections = {}, [], []
        # Libraries are numbered in load order, which can differ.
        libraries = [r[2] for r in rows if r[0] == 'library']

        def origin(o):
            return libraries[int(o)] if o.isdigit() and int(o) < len(libraries) else o

        rows = [r for r in rows if BINDER not in r]
        for r in rows:
            if r[0] == 'section':
                sections.append((int(r[3], 16), int(r[3], 16) + int(r[4], 16)))
            elif r[0] == 'symbol' and r[4] == 'inside':
                places.setdefault(r[1], []).append(int(r[6], 16))
            elif r[0] == 'pointer':
                slots.append((int(r[1], 16), int(r[5], 16) if r[4] == 'rebase' else (origin(r[5]), r[6], r[7])))
            match r[0]:
                case 'image':
                    view['image'].add(('image', r[1], r[2], r[3]))
                case 'platform' | 'install' | 'loader' | 'library' | 'runpath' | 'umbrella' | 'client' | 'strong':
                    view['image'].add(tuple(r))
                case 'segment' if r[1] != '__DATA':
                    view['image'].add(('segment', r[1], r[6], r[7], r[8]))
                case 'section' if r[2] not in SECTIONS:
                    section = (r[1], r[2], hex(int(r[7], 16) & ~ATTRIBUTES))
                    view['sections'].add(section)
                    if (r[4], r[7]) == ('0x8', '0x0'):
                        view['words'].add(section)
                case 'export':
                    view['exports'].add((r[1], r[2], r[3], origin(r[4]) if r[3] == 'reexport' else ''))
                case 'pointer' if r[4] == 'bind':
                    # The stage follows from the kind of fixups.
                    view['binds'].add((origin(r[5]), r[6], r[7], r[8]))
                case 'symbol' if r[4] == 'undefined':
                    view['undefined'].add((r[1], origin(r[5]), r[6]))
                case 'symbol' if 'e' in r[2]:
                    # N_WEAK_DEF
                    view['defined'].add((r[1], r[2], bool(int(r[3], 16) & 0x80), r[4]))
        view['offsets'] = any(r[0] == 'section' and r[2] == '__init_offsets' for r in rows)
        view['tables'] = {r[1] for r in rows if r[0] == 'table'}
        view['places'], view['slots'], view['at'] = places, slots, sorted(sections)
        return view

    def initializers(self, path):
        """The names of the functions that dyld runs at load, in order."""
        p = subprocess.run([self.image, '--dump', path], capture_output=True, text=True, timeout=120)
        rows = [line.split('\t') for line in p.stdout.splitlines()]
        names, pointers, found = {}, {}, []
        for r in rows:
            if r[0] == 'symbol' and r[4] == 'inside':
                names.setdefault(int(r[6], 16), set()).add(r[1])
            elif r[0] == 'pointer' and r[4] == 'rebase':
                pointers[int(r[1], 16)] = int(r[5], 16)
            elif r[0] == 'initializer':
                found.append(int(r[1], 16))
        for r in rows:
            # S_MOD_INIT_FUNC_POINTERS
            if r[0] == 'section' and int(r[7], 16) & 0xff == 9:
                start, size, offset = int(r[3], 16), int(r[4], 16), int(r[5], 16)
                with open(path, 'rb') as f:
                    held = f.read()[offset:offset + size]
                # A program with a fixed address holds them without fixups.
                found += [pointers.get(start + i, int.from_bytes(held[i:i + 8], 'little')) for i in range(0, size, 8)]
        return [sorted(names.get(a, [])) for a in found]

    def differences(self, ours, theirs, args=(), pointers=False):
        """How two images differ, as `KIND: +only ours -only theirs`. `args`
        links them: some differences are known to follow from an option.
        `pointers` also compares where each pointer is and leads, by symbol."""
        a, b = self.view(ours), self.view(theirs)
        if a is None or b is None or self.refusals(theirs):
            return []
        # A section with one word may hold only ld64.lld's word for dyld.
        b['sections'] -= b['words'] - a['sections']
        # Bald marks an image with selector stubs as an Objective-C one, or the
        # runtime would not register the selectors.
        a['sections'] -= {x for x in a['words'] - b['sections'] if x[1] == '__objc_imageinfo'}
        if a['offsets'] and not b['offsets']:
            # An offset cannot lead to an imported constructor without a stub.
            a['sections'] -= {x for x in a['sections'] - b['sections'] if x[1] in ('__stubs', '__got')}
        # `-rename_segment` also moves ld64.lld's lazy pointers, perhaps alone.
        named = {x[1] for x in a['image'] if x[0] == 'segment'}
        b['image'] = {x for x in b['image'] if x[:2] != ('segment', '__MYDATA') or x[1] in named}
        if '-no_data_const' in args:
            # ld64.lld still puts the initializers of some objects there.
            b['image'] = {x for x in b['image'] if x[:2] not in (('segment', '__DATA_CONST'), ('segment', '__CONST')) or x[1] in named}
        # ld64.lld counts weak definitions, and definitions that override weak
        # ones, even if they are hidden, where dyld cannot find them.
        public = {x[0] for x in b['exports']}
        b['image'] = {x for x in b['image'] if x[0] != 'strong' or x[1] in public}
        flagged = any(x[0] == 'image' and int(x[3], 16) & 0x8000 for x in a['image'])
        if not flagged and not any(x[0] == 'strong' for x in b['image']) and not any(x[1] == 'weak' for x in b['exports']):
            b['image'] = {x if x[0] != 'image' else x[:3] + (hex(int(x[3], 16) & ~0x8000),) for x in b['image']}
        if '-dead_strip' in args:
            # Which unused data goes is up to the linker, and with it perhaps
            # the last use of a weak name (0x10000). That what is left
            # suffices is for the checkers and for running the program.
            for v in (a, b):
                v['sections'] = set()
                v['image'] = {x if x[0] != 'image' else x[:3] + (hex(int(x[3], 16) & ~0x810000),)
                              for x in v['image'] if x[0] != 'segment'}
                for kind, at in (('binds', 1), ('undefined', 0)):
                    v[kind] = {x for x in v[kind] if x[at] != '__tlv_bootstrap'}
        if '-alias' in args or '-alias_list' in args:
            # ld64.lld hides aliases of hidden names, so it can miss that an
            # image has weak definitions (0x8000, 0x10000).
            for v in (a, b):
                v['image'] = {x if x[0] != 'image' else x[:3] + (hex(int(x[3], 16) & ~0x18000),) for x in v['image']}
        if '-no_compact_unwind' in args:
            # ld64.lld ignores it.
            b['sections'] = {x for x in b['sections'] if x[1] != '__unwind_info'}
        if '-flat_namespace' in args:
            # ld64.lld marks a name optional for the sake of whichever library
            # it found it in, though any library can then define it. And it
            # looks a weak definition up twice.
            both = {x[1] for x in a['binds'] if x[0] == 'weak'} & {x[1] for x in b['binds'] if x[0] == 'weak'}
            for v in (a, b):
                v['binds'] = {x[:3] for x in v['binds'] if x[0] != 'weak' and x[1] not in both}
                v['undefined'] = {x[:2] for x in v['undefined']}
        bound = {x[1] for x in b['binds']}
        b['undefined'] = {u for u in b['undefined'] if u in a['undefined'] or u[0] in bound}
        # A name in two images is bound twice with opcodes, once with chains.
        shared = {x[1] for x in a['binds'] if x[0] == 'weak'} & {x[1] for x in b['binds'] if x[0] == 'weak'}
        for v in (a, b):
            v['binds'] = {x if x[0] != 'weak' else x[:3] for x in v['binds'] if x[0] == 'weak' or x[1] not in shared}
        if chained(a) != chained(b):
            # Chains cannot say that a definition is a strong one of a weak name.
            for v in (a, b):
                v['image'] = {x for x in v['image'] if x[0] != 'strong'}
        passed_on = {x[0] for x in a['exports'] & b['exports'] if x[2] == 'reexport'}
        a['undefined'] = {u for u in a['undefined'] if u in b['undefined'] or u[0] not in passed_on}
        if '-dead_strip' in args:
            # Bald keeps more of files that cannot be split. An export list
            # that names a hidden symbol keeps it only in ld64.lld.
            for kind in ('undefined', 'binds', 'exports', 'defined'):
                a[kind] &= b[kind]
                if kind in ('undefined', 'binds') and any(x.startswith('-exported_symbol') for x in args):
                    b[kind] &= a[kind]
        if '-no_pie' in args:
            # It cannot move, so ld64.lld makes its name absolute.
            for v in (a, b):
                for kind in ('exports', 'defined'):
                    v[kind] = {x for x in v[kind] if x[0] != '__mh_execute_header'}
        own = {name for name, _, _, place in a['defined'] if place != 'undefined'}
        a['binds'] = {x for x in a['binds'] if x in b['binds'] or x[0] != 'flat' or x[1] not in own}
        return [f'{kind}: ' + ' '.join([f'+{x}' for x in sorted(a[kind] - b[kind], key=str)][:6]
                                       + [f'-{x}' for x in sorted(b[kind] - a[kind], key=str)][:6])
                for kind in KINDS if a[kind] != b[kind]] + (leads(a, b) if pointers and '-x' not in args else [])


def chained(view):
    return 'chained fixups' in view['tables']


def namer(view, names):
    """A function that names an address by the last name before it in its
    section, and the distance."""
    starts = {}
    for name in names:
        starts.setdefault(view['places'][name][0], []).append(name)
    order = sorted(starts)

    def name(address):
        i = bisect.bisect_right(order, address) - 1
        k = bisect.bisect_right(view['at'], (address, 1 << 64)) - 1
        if i < 0 or k < 0 or order[i] < view['at'][k][0] or address > view['at'][k][1]:
            return None
        return min(starts[order[i]]), address - order[i]
    return name


def leads(a, b):
    """Compare the pointers at places that both images name alike."""
    # The end of one section can be the start of the next.
    common = {n for n in a['places'] if not n.endswith(('_end', '_stop')) and len(a['places'][n]) == 1 and len(b['places'].get(n, [])) == 1}
    tables = []
    for v in (a, b):
        name, table = namer(v, common), {}
        for slot, target in v['slots']:
            if (where := name(slot)) and where[1] < 4096:
                table[where] = name(target) if isinstance(target, int) else target
        tables.append(table)
    ours, theirs = tables
    wrong = [f'{k}: {ours[k]} not {theirs[k]}' for k in sorted(ours.keys() & theirs.keys())
             if ours[k] and theirs[k] and ours[k] != theirs[k]
             # Far from a name, the data in between can be laid out differently.
             and (0 == ours[k][1] == theirs[k][1] or len(ours[k]) != len(theirs[k]))
             and k[1] < (64 if k[0].startswith('__ZTV') else 16)]
    return ['pointers: ' + ' '.join(wrong[:5])] if wrong else []


def shape(message):
    """A refusal without its names and numbers, to count like ones together."""
    return re.sub(r'\b(0x[0-9a-f]+|\d+)\b', 'N', re.sub(r'(symbol|export) \S+', r'\1 S', message))
