#!/usr/bin/env -S uv run --managed-python --script
# /// script
# requires-python = ">=3.13"
# dependencies = ["unicorn==2.1.4"]
# ///
"""Run bald's and ld64.lld's links of generated programs and compare what
they do.

Each seed generates a multi-TU C program (C++ with --cpp; with --eh, C++
that throws and catches) that prints
what it computes, optionally with self-checking assembly units. It is
compiled for arm64 or x86_64 macOS and linked by bald and by the pinned
ld64.lld in several variants: default, -dead_strip, -no_fixup_chains, ICF,
order files, an older platform (opcode fixups), a dylib split, archives,
flat namespace, re-exports, a bald -r round trip and random option mixes.
scripts/macho_dyld_emulator.py loads each image with its dylibs, applies the
fixups and runs it. Output and exit status must match ld64.lld's, and every
variant must match the default link. Mach-O only needs clang's Apple
targets: libSystem is a stub written into the work directory.

    uv run --script scripts/difftest-macho-runtime.py [--start N] [--count N]
        [--jobs N] [--bald PATH] [--cpp | --eh] [--work DIR] [--checkers DIR]

With --checkers, the proven checkers in DIR (scripts/macho_lean_checkers.py)
also read each of bald's images and compare it with ld64.lld's.

Results go to WORK/results.jsonl, one line per seed; a seed with a
difference keeps its work directory. Where ld64.lld refuses a link, bald's
is only checked against its default link; the `ropt` option mixes are only
checked that way too, and `zabs` (absolute symbol) lines are ignored.
"""
import argparse
import json
import os
import random
import shutil
import subprocess
import sys
import tempfile
import traceback
from concurrent.futures import ProcessPoolExecutor

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import macho_dyld_emulator  # noqa: E402
import macho_lean_checkers  # noqa: E402
import macho_runtime_asm  # noqa: E402
import macho_runtime_c  # noqa: E402
import macho_runtime_cpp  # noqa: E402
import macho_runtime_eh  # noqa: E402
from reference_lld import reference_lld  # noqa: E402

os.environ["BALD_INTERNAL_TEST_DEFAULT_INCREMENTAL"] = "0"
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

# What scripts/macho_dyld_emulator.py implements or maps as data.
LIBSYSTEM = """--- !tapi-tbd
tbd-version: 4
targets: [ TARGETS ]
install-name: '/usr/lib/libSystem.B.dylib'
current-version: 1319
exports:
  - targets: [ TARGETS ]
    symbols: [ _printf, _sprintf, _puts, _putchar, _malloc, _calloc, _free, _memcpy, _memmove, _memset,
               _bzero, ___bzero, _strlen, _strcmp, _strcpy, _abs, _exit, _abort, _atexit, _write,
               ___chkstk_darwin, _dlopen, _dlsym, ___stack_chk_fail, ___stack_chk_guard, _ext_data_arr,
               ___cxa_atexit, __tlv_bootstrap, dyld_stub_binder, ___gxx_personality_v0, __Unwind_Resume,
               ___cxa_begin_catch, ___cxa_end_catch, ___cxa_allocate_exception, ___cxa_free_exception, ___cxa_throw, ___cxa_rethrow,
               __ZSt9terminatev, __ZTIi, __ZTIPKc,
               _objc_msgSend, __objc_empty_cache, _OBJC_METACLASS_$_NSObject, __ZdlPv, __ZdlPvm, __Znwm,
               __ZTVN10__cxxabiv117__class_type_infoE, __ZTVN10__cxxabiv120__si_class_type_infoE ]
    weak-symbols: [ ___cxa_pure_virtual ]
    thread-local-symbols: [ _errno_tlv ]
...
""".replace('TARGETS', 'arm64-macos, x86_64-macos, arm64-ios, arm64-ios-simulator, x86_64-ios-simulator,'
            ' arm64-maccatalyst, x86_64-maccatalyst')

OPTION_POOL = [
    ['-no_data_const'], ['-data_const'], ['-rename_segment', '__DATA', '__MYDATA'],
    ['-rename_section', '__TEXT', '__cstring', '__TEXT', '__mystr'],
    ['-rename_section', '__DATA', '__data', '__DATA', '__mydata'],
    ['-no_deduplicate'], ['-deduplicate'], ['-no_dead_strip_inits_and_terms', '-dead_strip'], ['-export_dynamic'],
    ['-ignore_optimization_hints'], ['-bind_at_load'], ['-no_compact_unwind'], ['-fixup_chains'], ['-init_offsets'],
    ['-sectalign', '__DATA', '__data', '0x4000'], ['-max_default_common_align', '0x2'], ['-commons', 'use_dylibs'],
    ['-headerpad_max_install_names'], ['-stack_size', '0x1000000'], ['-pagezero_size', '0x4000'],
    ['-no_function_starts'], ['-unaligned_pointers', 'suppress'], ['-no_weak_imports'],
    ['-sectcreate', '__DATA', '__blob', 'order.txt'], ['-dead_strip'], ['-no_fixup_chains'], ['--icf=safe'],
    ['-no_uuid'], ['-merge_zero_fill_sections'], ['-order_file', 'order.txt'], ['-keep_private_externs'],
    ['-search_paths_first'], ['-no_adhoc_codesign'],
]


class Linkers:
    def __init__(self, bald, lld, sdk, checkers=None):
        self.bald, self.lld, self.sdk, self.checkers = bald, lld, sdk, checkers


def sh(cmd, cwd):
    p = subprocess.run(cmd, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=300)
    return p.returncode, p.stdout.decode('latin1', 'replace')


def write_sdk(work):
    sdk = os.path.join(work, 'sdk')
    os.makedirs(os.path.join(sdk, 'usr', 'lib'), exist_ok=True)
    for name in ('libSystem.tbd', 'libSystem.B.tbd'):
        with open(os.path.join(sdk, 'usr', 'lib', name), 'w') as f:
            f.write(LIBSYSTEM)
    return sdk


def link(linker, sdk, arch, objs, out, extra, cwd, plat='13.0'):
    cmd = linker + ['-arch', arch, '-platform_version', 'macos', plat, plat, '-syslibroot', sdk, '-lSystem']
    return sh(cmd + objs + extra + ['-o', out], cwd)


def with_check(files, name):
    main = files['tm.c']
    main = main.replace('int main(void) {', 'void %s(void);\nint main(void) {' % name)
    files['tm.c'] = main.replace('  return (int)(acc', '  %s();\n  return (int)(acc' % name)


def without_zabs(result):
    if not result or 'out' not in result:
        return result
    return dict(result, out='\n'.join(x for x in result['out'].split('\n') if not x.startswith('zabs')))


def one(seed, work, linkers, cpp, eh):
    r = random.Random(seed * 7919 + 1)
    bald, lld, sdk = [linkers.bald, '--no-fork'], [linkers.lld], linkers.sdk
    arch = r.choice(['arm64', 'x86_64'])
    opt = r.choice(['-O0', '-O1', '-O2', '-Os', '-Oz'])
    fcommon = r.random() < 0.4
    wd = os.path.join(work, 's%d' % seed)
    shutil.rmtree(wd, ignore_errors=True)
    os.makedirs(wd)
    g = macho_runtime_c.Gen(seed, {'fcommon': fcommon})
    files = g.gen()
    if cpp:
        files = (macho_runtime_eh if eh else macho_runtime_cpp).gen(seed)
    extra_order = []
    if not cpp:
        if r.random() < 0.8:
            asm = macho_runtime_asm.gen_asm(g, arch, r)
            if asm:
                files['tz.s'], files['tzc.c'] = asm
                with_check(files, 'checkz')
        if r.random() < 0.5:
            files['ty.s'], files['tyc.c'], order = macho_runtime_asm.gen_asm2(arch, r)
            extra_order += order
            with_check(files, 'checky')
        if r.random() < 0.5:
            files['tw.s'], files['twc.c'], order = macho_runtime_asm.gen_asm3(arch, r)
            extra_order += order
            with_check(files, 'checkw')
    for name, text in files.items():
        with open(os.path.join(wd, name), 'w') as f:
            f.write(text)
    cflags = ['-target', '%s-apple-macos13' % arch, opt, '-w', '-fcommon' if fcommon else '-fno-common']
    for flag, chance in (('-ffunction-sections', 0.3), ('-fdata-sections', 0.3), ('-fno-unwind-tables', 0.2),
                         ('-fno-register-global-dtors-with-atexit', 0.3)):
        if r.random() < chance:
            cflags.append(flag)
    if cpp:
        cflags += ['-std=c++17', '-fno-threadsafe-statics'] + ([] if eh else ['-fno-exceptions'])
        if eh and '-fno-unwind-tables' in cflags:
            cflags.remove('-fno-unwind-tables')
        if not eh and r.random() < 0.5:
            cflags.append('-fno-rtti')
    objs = []
    main_obj = None
    for name in sorted(files):
        if name.endswith('.hpp'):
            continue
        obj = name.rsplit('.', 1)[0] + '.o'
        rc, out = sh(['clang++' if name.endswith('.cpp') else 'clang'] + cflags + ['-c', name, '-o', obj], wd)
        if rc:
            return dict(seed=seed, status='cc-fail', msg=out[:500])
        if name in ('tm.c', 'tm.cpp'):
            main_obj = obj
        else:
            objs.append(obj)
    objs.append(main_obj)
    variants = ['def', 'ropt1', 'ropt2', 'ropt3'] + ([] if cpp else ['flat', 'dsd', 'reexp'])
    variants += ['icfsafe', 'ds', 'nc', 'icf', 'ord', 'old', 'dylib', 'r', 'combo', 'ar']
    variants += ['nopie'] if arch == 'x86_64' else []
    old_platform = '11.0' if arch == 'arm64' else '10.15'
    results = {}
    diffs = []
    for vname in variants:
        plat = '13.0'
        objs_v = list(objs)
        extra = []
        if vname == 'ds':
            extra = ['-dead_strip']
        elif vname == 'nc':
            extra = ['-no_fixup_chains']
        elif vname.startswith('ropt'):
            if not os.path.exists(os.path.join(wd, 'order.txt')):
                with open(os.path.join(wd, 'order.txt'), 'w') as f:
                    f.write('_main\n')
            for option in r.sample(OPTION_POOL, r.randint(1, 4)):
                # It drops the table exceptions unwind through.
                if not (eh and option == ['-no_compact_unwind']):
                    extra += option
            if r.random() < 0.3:
                plat = old_platform
        elif vname == 'icfsafe':
            extra = ['--icf=safe'] + (['-dead_strip'] if r.random() < 0.5 else [])
        elif vname == 'icf':
            extra = ['--icf=all']
        elif vname == 'ord':
            syms = [] if cpp else (['_' + f['name'] for f in g.funcs] + ['_' + x['name'] for x in g.globals]
                                   + ['_main', '_helper', '_check0'] + extra_order)
            syms += ['__Z6check0v', '__Z6check1v', '__ZN3ObjC1Ei', '__Z3seli', '__Z8lazy_vali', '__Z11counter_refv']
            r.shuffle(syms)
            with open(os.path.join(wd, 'order.txt'), 'w') as f:
                f.write('\n'.join(syms) + '\n')
            extra = ['-order_file', 'order.txt']
        elif vname == 'old':
            plat = old_platform
        elif vname == 'combo':
            for option, chance in (('-dead_strip', 0.5), ('-no_fixup_chains', 0.5), ('--icf=all', 0.5)):
                if r.random() < chance:
                    extra.append(option)
            if r.random() < 0.3:
                plat = old_platform
            extra = extra or ['-dead_strip']
        elif vname == 'nopie':
            extra = ['-no_pie'] + (['-no_fixup_chains'] if r.random() < 0.5 else [])
        elif vname == 'ar':
            if os.path.exists(os.path.join(wd, 'libx.a')):
                os.unlink(os.path.join(wd, 'libx.a'))
            sh(['llvm-ar', 'rcs', 'libx.a'] + objs[:-1], wd)
            objs_v = [objs[-1], 'libx.a']
        elif vname == 'r':
            # ld64.lld has no -r, so both link bald's relocatable output.
            rc, out = sh(bald + ['-arch', arch, '-r'] + objs + ['-o', 'rel.o'], wd)
            if rc:
                diffs.append(dict(variant='r', kind='r-fail', msg=out[:400]))
                continue
            objs_v = ['rel.o']
        res = {}
        images = {}
        for lname, linker in (('bald', bald), ('lld', lld)):
            exe = '%s.%s' % (vname, lname)
            dylibs = []
            if vname in ('flat', 'dsd', 'reexp', 'dylib'):
                lib = 'lib%s.dylib' % lname
                install = os.path.join(wd, lib) if vname == 'reexp' else '/usr/lib/libgen.dylib'
                lib_extra = ['-flat_namespace', '-undefined', 'dynamic_lookup'] if vname == 'flat' else []
                rc, out = link(linker, sdk, arch, objs[:-1], lib, ['-dylib', '-install_name', install] + lib_extra, wd,
                               plat)
                dylibs = [os.path.join(wd, lib)]
                if rc == 0 and vname == 'dsd':
                    with open(os.path.join(wd, 'un.c'), 'w') as f:
                        f.write('int unused_fn(void) { return 1; }\n')
                    sh(['clang', '-target', '%s-apple-macos13' % arch, '-c', 'un.c', '-o', 'un.o'], wd)
                    unused = 'libun%s.dylib' % lname
                    rc, out = link(linker, sdk, arch, ['un.o'], unused, ['-dylib', '-install_name', '/usr/lib/libun.dylib'],
                                   wd, plat)
                    if rc == 0:
                        rc, out = link(linker, sdk, arch, objs[-1:] + [unused, lib], exe, ['-dead_strip_dylibs'], wd, plat)
                elif rc == 0 and vname == 'reexp':
                    with open(os.path.join(wd, 'um.c'), 'w') as f:
                        f.write('int umbrella_fn(void) { return 2; }\n')
                    sh(['clang', '-target', '%s-apple-macos13' % arch, '-c', 'um.c', '-o', 'um.o'], wd)
                    umbrella = 'libum%s.dylib' % lname
                    rc, out = link(linker, sdk, arch, ['um.o', lib], umbrella,
                                   ['-dylib', '-install_name', '/usr/lib/libumbrella.dylib', '-reexport_library', lib],
                                   wd, plat)
                    if rc == 0:
                        rc, out = link(linker, sdk, arch, objs[-1:] + [umbrella], exe, [], wd, plat)
                    dylibs = [os.path.join(wd, umbrella), os.path.join(wd, lib)]
                elif rc == 0:
                    rc, out = link(linker, sdk, arch, objs[-1:] + [lib], exe,
                                   ['-flat_namespace'] if vname == 'flat' else [], wd, plat)
            else:
                rc, out = link(linker, sdk, arch, objs_v, exe, extra, wd, plat)
            if rc:
                res[lname] = dict(link_error='\n'.join(x for x in out.splitlines() if 'warning' not in x)[:600])
                continue
            res[lname] = macho_dyld_emulator.run(arch, os.path.join(wd, exe), dylibs)
            images[lname] = [os.path.join(wd, exe)] + dylibs
        results[vname] = (res, extra)
        if linkers.checkers:
            # A damaged image can still behave, and an image can be wrong
            # about something that this program does not use.
            for image in images.get('bald', []):
                for message in linkers.checkers.refusals(image):
                    diffs.append(dict(variant=vname, kind='checker', image=image, msg=message, extra=extra, plat=plat))
            for ours, theirs in zip(images.get('bald', []), images.get('lld', [])):
                for message in linkers.checkers.differences(ours, theirs, extra or ()):
                    diffs.append(dict(variant=vname, kind='view', image=ours, msg=message, extra=extra, plat=plat))
        b, l = res.get('bald'), res.get('lld')
        if b and 'out' in b:
            bad = [ln for ln in b['out'].splitlines()
                   if ln.split(' ')[0].rstrip('0123456789') in ('zabs', 'zq', 'zqe', 'zd', 'zp', 'zg', 'zl') and ' 0' in ln]
            if bad:
                diffs.append(dict(variant=vname, kind='selfcheck', bad=bad, extra=extra))
        b, l = without_zabs(b), without_zabs(l)
        if l and 'zabs' in l.get('link_error', ''):
            l = b
        # Where only ld64.lld refuses (a -no_pie GOT load beyond 4 GiB, say),
        # the comparison with the default link below still checks bald.
        # ld64.lld can also write two unwind entries for one address.
        lld_refused = l and ('link_error' in l or l.get('error', '').startswith('unwind:'))
        if b != l and not lld_refused and not vname.startswith('ropt'):
            diffs.append(dict(variant=vname, extra=extra, plat=plat, bald=b, lld=l))
    # Every variant that keeps one image must behave like the default link.
    base = results['def'][0].get('lld')
    if not base or 'out' not in base or base.get('error', '').startswith('unwind:'):
        base = results['def'][0].get('bald')
    base = without_zabs(base)
    for vname, (res, extra) in results.items():
        if vname in ('dylib', 'ar', 'flat', 'dsd', 'reexp'):
            continue
        b = without_zabs(res.get('bald'))
        if (vname in ('icf', 'combo') or '-deduplicate' in extra) and b and 'out' in b and base and 'out' in base:
            # Folded functions may share an address, which `twin` lines print.
            strip = lambda o: '\n'.join(x for x in o.split('\n') if not x.startswith('twin'))
            if strip(b['out']) == strip(base['out']) and b.get('exit') == base.get('exit'):
                continue
        if vname.startswith('ropt') and b and 'link_error' in b and 'link_error' in res.get('lld', {}):
            continue
        already = any(d['variant'] == vname and d.get('kind') not in ('selfcheck', 'checker', 'view') for d in diffs)
        if base and b and 'error' not in base and b != base and not already:
            diffs.append(dict(variant=vname, kind='vs-def', extra=extra, bald=b, lld_def=base))
    status = dict(seed=seed, arch=arch, opt=opt, cflags=cflags, status='diff' if diffs else 'ok', diffs=diffs)
    if not diffs:
        if base and 'error' in base:
            status.update(status='emu-error', err=base['error'])
        shutil.rmtree(wd, ignore_errors=True)
    return status


def safe(job):
    try:
        return one(*job)
    except Exception:
        return dict(seed=job[0], status='exc', msg=traceback.format_exc()[-1500:])


def main():
    parser = argparse.ArgumentParser(description=__doc__.split('\n\n')[0])
    parser.add_argument('--start', type=int, default=0)
    parser.add_argument('--count', type=int, default=20)
    parser.add_argument('--jobs', type=int, default=min(4, os.cpu_count() or 1))
    parser.add_argument('--bald', default=os.path.join(ROOT, 'target', 'release', 'bald'))
    parser.add_argument('--cpp', action='store_true', help='generate C++ programs instead of C')
    parser.add_argument('--eh', action='store_true', help='generate C++ programs that throw exceptions')
    parser.add_argument('--checkers', metavar='DIR', help='also check each image with the Lean checkers in DIR '
                        '(see scripts/macho_lean_checkers.py)')
    parser.add_argument('--work', help='work directory (default: a new temporary one)')
    args = parser.parse_args()
    if not os.path.exists(args.bald):
        sys.exit(f'build the release binary first ({args.bald} missing)')
    probe = subprocess.run(['clang', '-target', 'arm64-apple-macos13', '-c', '-x', 'c', '-', '-o', os.devnull],
                           input=b'int f(void){return 0;}', capture_output=True)
    if probe.returncode != 0:
        print('skipping: needs clang with Apple targets; no Mach-O programs were run')
        return 0
    work = args.work or tempfile.mkdtemp(prefix='bald-macho-runtime-')
    sdk = write_sdk(work)
    linkers = Linkers(os.path.abspath(args.bald), reference_lld('ld64.lld'), sdk,
                      macho_lean_checkers.Checkers(args.checkers) if args.checkers else None)
    jobs = [(seed, work, linkers, args.cpp or args.eh, args.eh) for seed in range(args.start, args.start + args.count)]
    counts = {}
    with open(os.path.join(work, 'results.jsonl'), 'a') as log, ProcessPoolExecutor(args.jobs) as pool:
        for status in pool.map(safe, jobs):
            log.write(json.dumps(status) + '\n')
            log.flush()
            kind = status['status']
            counts[kind] = counts.get(kind, 0) + 1
            detail = ''
            if kind == 'diff':
                detail = ' '.join(sorted({'%s/%s' % (d['variant'], d.get('kind', '')) for d in status['diffs']}))
            elif kind in ('exc', 'cc-fail', 'emu-error'):
                detail = (status.get('msg') or status.get('err') or '')[-300:]
            print(status['seed'], kind, status.get('arch', ''), status.get('opt', ''), detail, flush=True)
    print('done:', ', '.join('%d %s' % (n, k) for k, n in sorted(counts.items())), '; results in', work)
    if counts.get('ok', 0) == 0:
        print('NOTHING PASSED: this is not a pass')
    return 1 if counts.get('diff') or counts.get('exc') else 0


if __name__ == '__main__':
    sys.exit(main())
