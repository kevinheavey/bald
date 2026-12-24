#!/usr/bin/env -S uv run --managed-python --script
# /// script
# requires-python = ">=3.13"
# dependencies = ["unicorn==2.1.4"]
# ///
"""Link generated programs with unusual options and check the images.

Each seed takes a program of difftest-macho-runtime.py, adds an assembly
file with rare sections and symbols (macho_runtime_rare.py), and splits the
objects at random between the command line, archives and a dylib. Bald and
the pinned ld64.lld link each image with the same random options: export
lists, aliases, renamed sections, library kinds, platforms and so on. Then

- the Lean checkers must accept Bald's image,
- both images must tell dyld the same: names, libraries, flags, sections,
  and where each pointer leads, by symbol,
- both programs must do the same in macho_dyld_emulator.py,
- and the linkers must agree about whether the link works at all.

    uv run --script scripts/fuzz-macho-options.py --checkers DIR
        [--start N] [--count N] [--seconds N] [--jobs N] [--bald PATH] [--work DIR]

scripts/macho_lean_checkers.py says how to build DIR. `EXPECTED` lists the
differences that Bald intends. A seed with a difference keeps its directory,
where `cmd.N.LINKER` repeats a link.
"""
import argparse
from concurrent.futures import ProcessPoolExecutor
import importlib.util
import json
import os
import random
import re
import shlex
import shutil
import subprocess
import sys
import tempfile
import time
import traceback

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import macho_dyld_emulator  # noqa: E402
import macho_lean_checkers  # noqa: E402
import macho_runtime_asm  # noqa: E402
import macho_runtime_c  # noqa: E402
import macho_runtime_cpp  # noqa: E402
import macho_runtime_eh  # noqa: E402
import macho_runtime_rare  # noqa: E402
from reference_lld import reference_lld  # noqa: E402

spec = importlib.util.spec_from_file_location('macho_runtime', os.path.join(HERE, 'difftest-macho-runtime.py'))
runtime = importlib.util.module_from_spec(spec)
sys.modules['macho_runtime'] = runtime  # for pickling
spec.loader.exec_module(runtime)

# (what a complaint must match, why it is not a bug in Bald)
EXPECTED = [
    # clanker-docs/compatibility.md: an alias is global even if its target is hidden.
    (r"^view: (exports|defined): (\+\('_\w+_(alias|listed)\d+'.*?\) ?)+$", 'ld64.lld ignores -alias_list, and hides aliases'),
    (r'^refused: .*direct reference to \S+, which this image does not define', 'ld64.lld takes a dynamic_lookup name to be at address 0 in PC-relative code'),
    (r'^accepted: .*PLEASE submit a bug report', 'ld64.lld crashes'),
    (r'^accepted: .*relocation BRANCH26 is out of range', 'ld64.lld extends branches only in __text'),
    (r'^accepted: .*conflicts with synthetic section \S+__got', 'it does so even if the link needs no other'),
    (r'^accepted: .*TODO: support aliasing', 'ld64.lld cannot alias every symbol'),
    (r'^accepted: .*relocation GOT_LOAD is out of range.*__mh_execute_header', 'ld64.lld takes it to be at address 0 without -pie'),
    (r'^accepted: .*TLV\w* relocation requires that symbol _\w+ be thread-local', 'ld64.lld takes a dynamic_lookup name not to be'),
    (r'^refused: .*needs a (rebase|bind), but segment __RARE is not writable', 'ld64.lld writes a program that dyld cannot start'),
    (r'^view: (exports|defined): (-\(\'_(cmn|arr|rare_cmn)\d+\'.*?\) ?)+$', 'ld64.lld exports hidden commons'),
    (r'^accepted: .*unable to locate re-export with install name', 'ld64.lld needs the libraries of a -bundle_loader'),
    (r"^view: image: \+\('library', 'MachoLink.Loading.weak', '/usr/lib/libSystem.B.dylib'[^)]*\) "
     r"-\('library', 'MachoLink.Loading.regular', '/usr/lib/libSystem.B.dylib'[^)]*\)$",
     'only optional names come from it, but ld64.lld also asks it for dyld_stub_binder'),
    (r"^view: exports: (-\('\w+', '(-|weak)', 'reexport'.*?\) ?)+$", 'ld64.lld re-exports names from programs'),
    (r"^view: (undefined|binds): (\+\('_(cmn|arr|rare_cmn)\d+', 'flat'.*?\) ?|\+\('flat', '_(cmn|arr|rare_cmn)\d+'.*?\) ?)+"
     r"(-\('_(cmn|arr|rare_cmn)\d+', '/usr/lib/libgen.dylib'.*?\) ?|-\('/usr/lib/libgen.dylib', '_(cmn|arr|rare_cmn)\d+'.*?\) ?)+$",
     'they are hidden commons of the dylib, which ld64.lld exports'),
    (r'^refused: .*input section \S+__got conflicts with a synthetic section',
     'ld64.lld refuses it too, or leaves the slots of that section empty'),
    (r"^view: image: \+\('library', 'MachoLink.Loading.reexport', '/usr/lib/libgen.dylib'[^)]*\)$",
     'ld64.lld drops an unused library that allows it, even if told to re-export it'),
    (r"^view: pointers: \('(_zq\d+|_pages)', \d+\): \('[\w$]+', 0\) not \('[\w$]+', 0\)$",
     'they lead past the end of some data, and the program checks them'),
]


class Names:
    """The symbols of some objects."""

    def __init__(self, objects, cwd):
        rc, out = runtime.sh(['llvm-nm', '-m', '--no-sort'] + objects, cwd)
        self.defined, self.weak, self.hidden, self.undefined, self.local = set(), set(), set(), set(), set()
        for line in out.splitlines():
            name = line.split(' (')[0].split()[-1] if line.endswith(')') and ' (alt' in line else line.split()[-1:]
            name = name if isinstance(name, str) else (name[0] if name else '')
            if not name.startswith('_') or line.endswith(':'):
                continue
            if '(undefined)' in line:
                self.undefined.add(name)
            elif 'private external' in line:
                self.hidden.add(name)
            elif 'weak external' in line:
                self.weak.add(name)
            elif 'non-external' in line:
                self.local.add(name)
            elif ' external ' in line:
                self.defined.add(name)

    @property
    def exported(self):
        return sorted(self.defined | self.weak)


def pattern(r, name):
    """A name or a pattern that matches it."""
    if len(name) < 4 or r.random() < 0.7:
        return name
    at = r.randint(2, len(name) - 1)
    return r.choice([name[:at] + '*', name[:at] + '?' + name[at + 1:], '*' + name[at:],
                     name[:at] + '[' + name[at] + 'Z]' + name[at + 1:]])


def names_file(r, wd, file, names):
    lines = []
    for name in names:
        lines.append(r.choice(['', '', '  ']) + pattern(r, name) + r.choice(['', '', ' ', '   # why']))
        if r.random() < 0.1:
            lines.append(r.choice(['', '# a comment']))
    with open(os.path.join(wd, file), 'w') as f:
        f.write('\n'.join(lines) + r.choice(['', '\n']))
    return file


def options(r, wd, tag, names, kind, arch, macos):
    """Random options for one image: `kind` is exe, dylib or bundle."""
    out = []
    every = names.exported
    some = lambda k: r.sample(every, min(len(every), k)) if every else ['_main']
    anything = sorted(names.defined | names.weak | names.hidden | names.local)
    needed = ['_main'] if kind == 'exe' else []

    def maybe(chance, *choices):
        if r.random() < chance:
            out.extend(r.choice(choices))

    maybe(0.4, ['-dead_strip'])
    maybe(0.1, ['-dead_strip', '-no_dead_strip_inits_and_terms'])
    # Lists of exports.
    if r.random() < 0.35:
        match r.randint(0, 5):
            case 0:
                for name in some(r.randint(1, 5)):
                    out += ['-exported_symbol', pattern(r, name)]
            case 1:
                out += ['-exported_symbols_list', names_file(r, wd, f'{tag}.exp', some(r.randint(1, 12)) + needed)]
            case 2:
                for name in some(r.randint(1, 5)):
                    out += ['-unexported_symbol', pattern(r, name)]
            case 3:
                out += ['-unexported_symbols_list', names_file(r, wd, f'{tag}.unexp', some(r.randint(1, 12)))]
            case 4:
                out += ['-no_exported_symbols']
            case 5:
                out += ['-export_dynamic']
    # The -u loads the member with an alias's target: ld64.lld does not.
    if r.random() < 0.2 and every:
        for i in range(r.randint(1, 3)):
            target = r.choice(every)
            out += ['-u', target, '-alias', target, f'_{tag}_alias{i}']
    if r.random() < 0.1 and every:
        with open(os.path.join(wd, f'{tag}.alias'), 'w') as f:
            for i in range(r.randint(1, 4)):
                target = r.choice(every)
                out += ['-u', target]
                f.write(f'{target} _{tag}_listed{i}{r.choice(["", "  # why"])}\n')
        out += ['-alias_list', f'{tag}.alias']
    if r.random() < 0.15:
        for name in some(r.randint(1, 3)):
            out += ['-u', name]
    if r.random() < 0.3 and anything:
        order = r.sample(anything, min(len(anything), r.randint(1, 60)))
        lines = [r.choice(['', '', '', f'{arch}:', 'x86_64:' if arch != 'x86_64' else 'arm64:']) + n for n in order]
        with open(os.path.join(wd, f'{tag}.order'), 'w') as f:
            f.write('\n'.join(lines + ['_not_there']) + '\n')
        out += ['-order_file', f'{tag}.order']
    maybe(0.2, ['-x'], ['-S'], ['-S', '-x'])
    if r.random() < 0.08 and names.local:
        chosen = r.sample(sorted(names.local), min(len(names.local), 5))
        flag = r.choice(['-non_global_symbols_strip_list', '-non_global_symbols_no_strip_list'])
        out += [flag, names_file(r, wd, f'{tag}.locals', chosen)]
    # Layout.
    maybe(0.1, ['-rename_section', '__DATA', '__data', '__DATA', '__mydata'],
          ['-rename_section', '__TEXT', '__const', '__RODATA', '__const'],
          ['-rename_section', '__DATA', '__mysect0', '__DATA', '__mysect1'],
          ['-rename_section', '__TEXT', '__text', '__TEXT', '__code'],
          ['-rename_section', '__DATA', '__const', '__DATA_CONST', '__const'])
    maybe(0.08, ['-rename_segment', '__DATA', '__MYDATA'], ['-rename_segment', '__RARE', '__DATA'],
          ['-rename_segment', '__DATA_CONST', '__CONST'])
    maybe(0.1, ['-sectcreate', '__DATA', '__blob', 'blob'], ['-sectcreate', '__TEXT', '__info_plist', 'blob'],
          ['-sectcreate', '__NEW', '__blob', 'blob'], ['-sectcreate', '__TEXT', '__empty', '/dev/null'])
    maybe(0.05, ['-add_empty_section', '__NEW', '__none'], ['-add_empty_section', '__DATA', '__none'])
    # Programs check the alignment of what is in `__bss`, up to 2^14.
    maybe(0.1, *[['-sectalign', *place, hex(1 << (14 if place[1] == '__bss' else r.randint(4, 14)))]
                 for place in (('__DATA', '__data'), ('__TEXT', '__text'), ('__DATA', '__bss'), ('__TEXT', '__cstring'))])
    maybe(0.08, ['-headerpad', hex(r.choice([0x20, 0x1000, 0x3f00]))], ['-headerpad_max_install_names'])
    maybe(0.1, ['-no_data_const'], ['-data_const'])
    maybe(0.06, ['-segprot', '__RARE', 'r', 'r'], ['-segprot', '__MINE', 'rwx' if arch == 'x86_64' and macos else 'rw', 'rw'])
    maybe(0.05, ['-merge_zero_fill_sections'])
    maybe(0.05, ['-max_default_common_align', r.choice(['0x1', '0x8', '0x1000'])])
    # Fixups and tables.
    maybe(0.3, ['-no_fixup_chains'], ['-fixup_chains'])
    maybe(0.1, ['-init_offsets'])
    maybe(0.1, ['-bind_at_load'])
    maybe(0.1, ['-no_function_starts'], ['-function_starts'])
    maybe(0.1, ['-no_data_in_code_info'], ['-data_in_code_info'])
    maybe(0.06, ['-no_uuid'])
    maybe(0.06, ['-no_adhoc_codesign'], ['-adhoc_codesign'])
    maybe(0.05, ['-no_source_version'])
    maybe(0.12, ['--icf=safe'], ['--icf=all'], ['-no_deduplicate'])
    maybe(0.1, ['--no-deduplicate-strings'], ['--deduplicate-strings'])
    maybe(0.05, ['-ignore_optimization_hints'])
    maybe(0.05, ['-separate_cstring_literal_sections'], ['-no_separate_cstring_literal_sections'])
    maybe(0.15, ['-rpath', '@loader_path/../x'], ['-rpath', '/a', '-rpath', '@executable_path'])
    maybe(0.05, ['-map', f'{tag}.map'])
    maybe(0.05, ['-objc_stubs_small'], ['-objc_stubs_fast'])
    if kind != 'exe':
        maybe(0.08, ['-image_base', '0x80000000', '-no_fixup_chains'])
    maybe(0.05, ['-keep_private_externs'])
    if kind == 'dylib':
        maybe(0.08 if '_checkrare' in names.defined else 0, ['-u', '_checkrare', '-init', '_checkrare'])  # ld64.lld ignores -init
        maybe(0.2, ['-current_version', '65535.255.1', '-compatibility_version', '1.2'])
        maybe(0.08, ['-mark_dead_strippable_dylib'])
        maybe(0.08, ['-umbrella', 'Whole'])
        maybe(0.08, ['-allowable_client', 'someone', '-allowable_client', 'fuzz'])
        maybe(0.05, ['-application_extension'])
    else:
        maybe(0.05, ['-client_name', 'fuzz'])
    if kind == 'exe':
        maybe(0.05, ['-stack_size', '0x800000'])
        maybe(0.05, ['-pagezero_size', '0x4000'])
        maybe(0.05, ['-dyld_env', 'DYLD_X=/y'])
        maybe(0.08, ['-e', '_main'])
        if arch == 'x86_64':
            maybe(0.1, ['-no_pie', '-no_fixup_chains'])
    return out


def with_check(files, main, name):
    hook = '#ifdef __cplusplus\nextern "C"\n#endif\nvoid %s(void);\n' % name
    text = re.sub(r'^int main\(', lambda m: hook + m[0], files[main], flags=re.M)
    head, tail = text.rsplit('  return ', 1)
    files[main] = head + '  %s();\n  return ' % name + tail


def program(r, seed, arch):
    """Source files by name, and the one with `main`."""
    style = r.choice(['c', 'c', 'c', 'cpp', 'eh'])
    fcommon = r.random() < 0.4
    if style == 'c':
        g = macho_runtime_c.Gen(seed, {'fcommon': fcommon})
        files, main = g.gen(), 'tm.c'
        if r.random() < 0.4 and (asm := macho_runtime_asm.gen_asm(g, arch, r)):
            files['tz.s'], files['tzc.c'] = asm
            with_check(files, main, 'checkz')
        if r.random() < 0.3:
            files['tw.s'], files['twc.c'], _ = macho_runtime_asm.gen_asm3(arch, r)
            with_check(files, main, 'checkw')
    else:
        files = (macho_runtime_eh if style == 'eh' else macho_runtime_cpp).gen(seed)
        main = 'tm.cpp' if 'tm.cpp' in files else next(n for n, t in files.items() if 'int main(' in t)
    if r.random() < 0.8:
        files['rare.s'], files['rarec.c'] = macho_runtime_rare.gen(arch, r)
        with_check(files, main, 'checkrare')
    flags = ['-w', r.choice(['-O0', '-O1', '-O2', '-Oz']), '-fcommon' if fcommon else '-fno-common']
    for flag, chance in (('-fno-unwind-tables', 0.15 if style != 'eh' else 0), ('-g', 0.15), ('-faddrsig', 0.15)):
        if r.random() < chance:
            flags.append(flag)
    cxx = ['-std=c++17', '-fno-threadsafe-statics'] + ([] if style == 'eh' else ['-fno-exceptions'])
    return files, main, flags, cxx, style


class Case:
    def __init__(self, seed, wd, linkers):
        self.seed, self.wd, self.linkers = seed, wd, linkers
        self.found, self.step = [], 0
        # Whether the programs of both linkers must do the same.
        self.runs_alike = True

    def complain(self, kind, message, **more):
        for match, _ in EXPECTED:
            if re.search(match, f'{kind}: {message}', re.S):
                return
        self.found.append(dict(kind=kind, msg=message, **more))

    def link(self, out, args):
        """Link one image with both linkers. True if both could."""
        self.step += 1
        ok = {}
        for name, linker in (('bald', [self.linkers.bald, '--no-fork']), ('lld', [self.linkers.lld])):
            where = os.path.join(self.wd, name)
            os.makedirs(where, exist_ok=True)
            command = linker + [a.replace('@@', name) for a in args] + ['-o', f'{name}/{out}']
            with open(os.path.join(self.wd, f'cmd.{self.step}.{name}'), 'w') as f:
                f.write(shlex.join(command) + '\n')
            rc, text = runtime.sh(command, self.wd)
            text = '\n'.join(x for x in text.splitlines() if 'warning' not in x)
            ok[name] = rc == 0
            if name == 'bald' and (rc < 0 or rc > 100 or 'panicked' in text or 'internal error' in text.lower()):
                self.complain('crash', text[:800], args=args)
            if name == 'bald':
                ours = text
        if ok['bald'] and not ok['lld'] and '-dead_strip' in args and any(a.startswith('-exported_symbol') for a in args) \
                and all('undefined symbol' in x for x in text.splitlines() if 'error:' in x):
            # An export list that names a hidden symbol keeps it, and what it uses, only in ld64.lld.
            return False
        if ok['bald'] != ok['lld']:
            what = ours if ok['lld'] else 'only bald links: ' + text
            self.complain('refused' if ok['lld'] else 'accepted', what[:800], args=args)
        if ok['bald']:
            for message in self.linkers.checkers.refusals(os.path.join(self.wd, 'bald', out)):
                self.complain('checker', message, args=args)
        if ok['bald'] and ok['lld']:
            for message in self.linkers.checkers.differences(os.path.join(self.wd, 'bald', out),
                                                             os.path.join(self.wd, 'lld', out), args,
                                                             pointers='--icf=all' not in args and '--icf=safe' not in args):
                self.complain('view', message, args=args)
        return ok['bald'] and ok['lld']


def one(seed, work, linkers):
    r = random.Random(seed * 104729 + 7)
    arch = r.choice(['arm64', 'x86_64'])
    wd = os.path.join(work, f's{seed}')
    shutil.rmtree(wd, ignore_errors=True)
    os.makedirs(wd)
    case = Case(seed, wd, linkers)
    files, main, flags, cxx, style = program(r, seed, arch)
    for name, text in files.items():
        with open(os.path.join(wd, name), 'w') as f:
            f.write(text)
    with open(os.path.join(wd, 'blob'), 'wb') as f:
        f.write(b'\x5a' * r.choice([1, 7, 4096, 16384, 16385]))
    # The platform, how Clang and the linkers call it, and its versions.
    system, triple, versions = 'macos', '{arch}-apple-macos{v}', (
        ['10.13', '10.15', '11.0', '12.0', '13.0', '14.0', '15.0'] if arch == 'x86_64' else ['11.0', '12.0', '13.0', '14.0', '15.0'])
    if r.random() < 0.12:
        system, triple = r.choice([('ios-simulator', '{arch}-apple-ios{v}-simulator'), ('mac-catalyst', '{arch}-apple-ios{v}-macabi')]
                                  + ([('ios', 'arm64-apple-ios{v}')] if arch == 'arm64' else []))
        versions = ['14.0', '15.0', '16.0', '17.0']
    target = ['-target', triple.format(arch=arch, v=r.choice(versions))]
    objs, main_obj = [], None
    for name in sorted(files):
        if name.endswith('.hpp'):
            continue
        obj = name.rsplit('.', 1)[0] + '.o'
        c = name.endswith('.cpp')
        rc, out = runtime.sh(['clang++' if c else 'clang'] + target + (flags if not name.endswith('.s') else [])
                             + (cxx if c else []) + ['-c', name, '-o', obj], wd)
        if rc:
            return dict(seed=seed, status='cc-fail', msg=out[:800])
        if name == main:
            main_obj = obj
        else:
            objs.append(obj)
    r.shuffle(objs)
    version = r.choice(versions)
    base = ['-arch', arch, '-platform_version', system, version, r.choice([version, '18.2']), '-syslibroot', linkers.sdk]

    if system == 'mac-catalyst':
        # Bald's default there, as in ld64, but not ld64.lld's.
        base.append('-data_const')
    if len(objs) > 1 and r.random() < 0.2:
        # Only Bald has -r. Both linkers must do the same with its object.
        joined = [objs.pop() for _ in range(r.randint(1, min(3, len(objs))))]
        rc, out = runtime.sh([linkers.bald, '--no-fork', '-r', '-arch', arch] + r.choice([[], [], ['-x'], ['-keep_private_externs']])
                             + joined + ['-o', 'joined.o'], wd)
        if rc:
            case.complain('refused', '-r: ' + out[:800], args=joined)
            return dict(seed=seed, status='diff', arch=arch, style=style, shape='-r', version=version, flags=flags, found=case.found)
        objs.insert(r.randint(0, len(objs)), 'joined.o')
        with open(os.path.join(wd, 'joined.o'), 'rb') as f:
            # MH_SUBSECTIONS_VIA_SYMBOLS. Without it, ld64.lld gives every
            # function the first exception table.
            case.runs_alike = style == 'c' or bool(int.from_bytes(f.read(28)[24:], 'little') & 0x2000)

    def grouped(objects, tag):
        """Command-line arguments for some objects: plain or in archives."""
        args, i = [], 0
        while i < len(objects):
            if r.random() < 0.65:
                args.append(objects[i])
                i += 1
                continue
            members = objects[i:i + r.randint(1, 3)]
            i += len(members)
            name = f'lib{tag}{i}.a'
            runtime.sh(['llvm-ar', r.choice(['rcs', 'rcs', 'rcsT']), name] + members, wd)
            args += r.choice([[name], [name], ['-force_load', name], ['-L.', f'-l{tag}{i}'],
                              ['-all_load', name], ['-ObjC', name], ['-L.', f'-hidden-l{tag}{i}']])
        if objects and r.random() < 0.05:
            # One list of files instead.
            files = [a for a in args if a.endswith('.o')]
            with open(os.path.join(wd, f'{tag}.files'), 'w') as f:
                f.write(''.join(x + '\n' for x in files))
            args = [a for a in args if a not in files] + (['-filelist', f'{tag}.files'] if files else [])
        return args

    kind = r.choice(['exe', 'exe', 'split', 'split', 'dylib', 'bundle'])
    lazy = []
    if r.random() < 0.05:
        lazy = ['-undefined', r.choice(['dynamic_lookup', 'warning', 'suppress'])]
    if kind in ('dylib', 'bundle'):
        inputs = objs + [main_obj]
        r.shuffle(inputs)
        extra = options(r, wd, 'only', Names(inputs, wd), kind, arch, system == 'macos')
        install = ['-install_name', '/usr/lib/libgen.dylib'] if kind == 'dylib' else []
        case.link('out', base + [f'-{kind}'] + install + grouped(inputs, 'k') + ['-lSystem'] + extra + lazy)
    else:
        libraries = []
        rest = objs
        ok = True
        if kind == 'split' and len(objs) > 1:
            cut = r.randint(1, len(objs))
            inside, rest = objs[:cut], objs[cut:]
            extra = options(r, wd, 'lib', Names(inside, wd), 'dylib', arch, system == 'macos')
            # The program has what the library lacks.
            ok = case.link('libgen.dylib', base + ['-dylib', '-install_name', '/usr/lib/libgen.dylib', '-undefined', 'dynamic_lookup']
                           + grouped(inside, 'd') + ['-lSystem'] + extra)
            libraries = r.choice([['@@/libgen.dylib'], ['@@/libgen.dylib'], ['-L@@', '-lgen'], ['-L@@', '-weak-lgen'],
                                  ['-weak_library', '@@/libgen.dylib'], ['-L@@', '-needed-lgen'], ['-L@@', '-reexport-lgen'],
                                  ['-needed_library', '@@/libgen.dylib'], ['@@/libgen.dylib', '-dead_strip_dylibs']])
        if ok:
            args = grouped(rest, 'e') + [main_obj]
            if r.random() < 0.3:
                args = [main_obj] + args[:-1]
            args += libraries
            args.insert(r.randint(0, len(args)) if '-force_load' not in args else len(args), '-lSystem')
            extra = options(r, wd, 'exe', Names(rest + [main_obj], wd), 'exe', arch, system == 'macos')
            flat = ['-flat_namespace'] if r.random() < 0.05 else []
            if case.link('exe', base + args + extra + flat + lazy):
                if r.random() < 0.15:
                    plugin(r, case, base, target, rest + [main_obj], extra)
                ran = {n: macho_dyld_emulator.run(arch, os.path.join(wd, n, 'exe'),
                                                  [os.path.join(wd, n, 'libgen.dylib')] if libraries else [])
                       for n in ('bald', 'lld')}
                folds = any(x.startswith('--icf') for x in extra)
                a, b = (behaviour(ran[n], folds) for n in ('bald', 'lld'))
                if a['error'] and b['error'] and not (a['error'] == b['error'] == 'import'):
                    a, b = dict(error='both'), dict(error='both')
                if case.runs_alike and a != b and not only_lld_wrong(a, b, extra) \
                        and not reordered(linkers.checkers, wd, sorted(a.get('out', [])) == sorted(b.get('out', []))):
                    case.complain('run', diff(a, b), args=args + extra)
    if not case.found:
        shutil.rmtree(wd, ignore_errors=True)
    return dict(seed=seed, status='diff' if case.found else 'ok', arch=arch, style=style, shape=kind, version=version,
                flags=flags, found=case.found)


def plugin(r, case, base, target, objects, options):
    """Link a bundle against the program that will load it."""
    exported = [n for n in Names(objects, case.wd).exported if re.fullmatch(r'_\w+', n)]
    if not exported or any('export' in x or x in ('-hidden', '-dead_strip') for x in options):
        return
    lines = ['.data', '.p2align 3', '.globl _plugin', '_plugin:']
    for name in r.sample(exported, min(len(exported), 6)):
        if r.random() < 0.3:
            lines.append(f'.weak_reference {name}')
        lines.append(f'.quad {name}')
    with open(os.path.join(case.wd, 'plugin.s'), 'w') as f:
        f.write('\n'.join(lines) + '\n')
    runtime.sh(['clang'] + target + ['-c', 'plugin.s'], case.wd)
    case.link('plugin', base + ['-bundle', '-bundle_loader', '@@/exe', 'plugin.o', '-lSystem']
              + r.choice([[], ['-flat_namespace'], ['-dead_strip'], ['-no_fixup_chains']]))


def reordered(checkers, wd, same_lines):
    """Whether the images run the same constructors in another order. Bald
    sorts archive members by their place on the command line if an object
    follows the archive, as ld64 does, and ld64.lld by when it loads them.
    Constructors that register destructors all have one name. If two do, look
    whether the programs print the `same_lines`."""
    for step in (1, 2):
        paths = []
        for name in ('bald', 'lld'):
            file = os.path.join(wd, f'cmd.{step}.{name}')
            if os.path.exists(file):
                with open(file) as f:
                    command = named(f.read())
                runtime.sh(command, wd)
                paths.append(os.path.join(wd, command[-1]))
        if paths:
            ours, theirs = (checkers.initializers(p) for p in paths)
            if sorted(ours) == sorted(theirs) and (ours != theirs or same_lines and any(ours.count(x) > 1 for x in ours)):
                return True
    return False


def named(command):
    """A link command that keeps the names of all symbols."""
    words, out, skip = shlex.split(command), [], False
    for word in words:
        if skip or word in ('-S', '-x'):
            skip = False
        elif word in ('-non_global_symbols_strip_list', '-non_global_symbols_no_strip_list'):
            skip = True
        else:
            out.append(word)
    at = out.index('-o') + 1
    return out[:at] + [out[at] + '.named']


def behaviour(ran, folds):
    if ran.get('error', '').startswith('call to unimplemented import'):
        # A name that the library hides from the program.
        return dict(error='import')
    lines = [x for x in ran.get('out', '').split('\n')
             if not x.startswith('zabs') and not (folds and x.startswith('twin'))]
    return dict(exit=ran.get('exit'), error=ran.get('error'), out=lines)


def only_lld_wrong(a, b, args):
    """Whether the lines differ only in tests that hold in Bald's program."""
    if a['error'] != b['error']:
        return not a['error']
    if '-rename_segment __DATA __MYDATA' in ' '.join(args):
        # Then ld64.lld breaks thread-locals, among others.
        return True
    if any(re.match(r'string \[.*[^\x20-\x7e]', y) for y in b['out']):
        # Pointers that ld64.lld left alone.
        return True
    return (a['error'], a['exit'], len(a['out'])) == (b['error'], b['exit'], len(b['out'])) and all(
        x == y or re.match(r'(page|slot|bounds|segment|offset|weak import|literal|z[a-z]+\d*) .*\b1$', x)
        and re.sub(r'( [01])+$', '', x) == re.sub(r'( [01])+$', '', y) for x, y in zip(a['out'], b['out']))


def diff(a, b):
    if a['error'] != b['error'] or a['exit'] != b['exit']:
        return f'bald {a["exit"]} {a["error"]}, lld {b["exit"]} {b["error"]}'
    pairs = [(x, y) for x, y in zip(a['out'], b['out']) if x != y]
    return f'bald printed {pairs[0][0]!r} and lld {pairs[0][1]!r}' if pairs else 'one printed more'


def safe(job):
    try:
        return one(*job)
    except Exception:
        return dict(seed=job[0], status='exc', msg=traceback.format_exc()[-1500:])


def main():
    parser = argparse.ArgumentParser(description=__doc__.split('\n\n')[0])
    parser.add_argument('--checkers', required=True, metavar='DIR')
    parser.add_argument('--start', type=int, default=0)
    parser.add_argument('--count', type=int, default=40)
    parser.add_argument('--seconds', type=float, help='start no new seed after this long, whatever --count says')
    parser.add_argument('--jobs', type=int, default=min(4, os.cpu_count() or 1))
    parser.add_argument('--bald', default=os.path.join(runtime.ROOT, 'target', 'ci-test', 'bald-macho'))
    parser.add_argument('--work', help='work directory (default: a new temporary one)')
    args = parser.parse_args()
    work = os.path.abspath(args.work or tempfile.mkdtemp(prefix='bald-macho-options-'))
    sdk = runtime.write_sdk(work)
    linkers = runtime.Linkers(os.path.abspath(args.bald), reference_lld('ld64.lld'), sdk,
                              macho_lean_checkers.Checkers(args.checkers))
    stop = time.monotonic() + args.seconds if args.seconds else None
    seeds = range(args.start, args.start + (1 << 30 if stop else args.count))

    def jobs():
        for seed in seeds:
            if stop and time.monotonic() > stop:
                return
            yield seed, work, linkers

    counts = {}
    with open(os.path.join(work, 'results.jsonl'), 'a') as log, ProcessPoolExecutor(args.jobs) as pool:
        waiting = []
        source = jobs()
        more = True
        while more or waiting:
            while more and len(waiting) < 2 * args.jobs:
                job = next(source, None)
                if job is None:
                    more = False
                else:
                    waiting.append(pool.submit(safe, job))
            if not waiting:
                break
            status = waiting.pop(0).result()
            log.write(json.dumps(status) + '\n')
            log.flush()
            counts[status['status']] = counts.get(status['status'], 0) + 1
            if status['status'] != 'ok':
                print(status['seed'], status['status'], status.get('arch', ''), status.get('shape', ''),
                      status.get('msg', '')[-600:],
                      '; '.join(f'{x["kind"]}: {x["msg"][:200]}' for x in status.get('found', [])), flush=True)
    print('done:', ', '.join(f'{n} {k}' for k, n in sorted(counts.items())), '; results in', work)
    return 0 if set(counts) == {'ok'} else 1


if __name__ == '__main__':
    sys.exit(main())
