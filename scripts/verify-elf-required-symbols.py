"""Check explicit ELF symbol requirements against GNU ld and LLVM LLD."""

import argparse
from itertools import product
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from elf_facts import Elf
from static_elf_verification import assemble, build_linker, dynamic_flags, require, section, verify_policy_harnesses


def fixtures(root, bfd):
    note = '\n.section .note.GNU-stack,"",@progbits\n'
    entry = '.globl _start\n_start: mov $60,%eax\nmov $23,%edi\nsyscall'
    (root / 'entry.o').write_bytes(assemble(root, entry + note))
    for name in ('a', 'b'):
        function = f'.globl {name}\n.type {name},@function\n{name}: ret\n.size {name},.-{name}'
        (root / f'{name}.o').write_bytes(assemble(root, function + note))
    subprocess.run(['ar', 'rcs', 'liba.a', 'a.o'], cwd=root, check=True)
    subprocess.run([bfd, '-shared', '-soname', 'both.so', 'a.o', 'b.o', '-o', 'both.so'], cwd=root, check=True)
    subprocess.run([bfd, '-shared', '-soname', 'b.so', 'b.o', '-o', 'b.so'], cwd=root, check=True)
    (root / 'ref.o').write_bytes(assemble(root, '.data\n.quad a' + note))


def checks(root, driver, lld):
    providers = {'absent': (), 'archive': ('liba.a',), 'object': ('a.o',),
                 'retained': ('--no-as-needed', 'both.so'), 'dropped': ('--as-needed', 'both.so')}
    modes = {'exec': (), 'pie': ('-pie',), 'shared': ('-shared',), 'partial': ('-r',)}
    policies = [(), ('--unresolved-symbols=ignore-all',), ('--warn-unresolved-symbols', '--fatal-warnings'),
                ('--noinhibit-exec', '--warn-unresolved-symbols', '--fatal-warnings'), ('-w', '--fatal-warnings')]
    requests = [(('-ua', '--undefined=b'), ()), (('--require-defined=a', '-ub'), ('a',)),
                (('--require-defined', 'a', '-ua', '--require-defined=b', '--require-defined=a'), ('a', 'b', 'a')),
                (('--require-defined=a', '--require-defined', 'b'), ('a', 'b'))]
    image = root / 'image'
    total = 0
    for provider, mode, policy, (flags, required) in product(providers, modes, policies, requests):
        if mode == 'partial' and provider in ('dropped', 'retained'):
            continue  # Direct DSO operands are invalid in partial links.
        image.unlink(missing_ok=True)
        args = [*driver, '-o', image, *modes[mode], *policy, 'entry.o', *flags, *providers[provider]]
        if mode in ('exec', 'pie'):
            args.append('--dynamic-linker=/lib64/ld-linux-x86-64.so.2' if provider == 'retained' else '--no-dynamic-linker')
        out = subprocess.run(args, cwd=root, capture_output=True, text=True, timeout=10)
        why = f'{args}\n{out.stderr}'
        total += 1
        if lld and required:
            require(out.returncode == 1 and not image.exists() and '--require-defined' in out.stderr
                    and 'unknown' in out.stderr.lower(), why)
            continue
        present = {'retained': {'a', 'b'}, 'archive': {'a'}, 'object': {'a'}}.get(provider, set())
        missing = [n for n in reversed(required) if n not in present]
        quiet = '-w' in policy
        publish = not missing or quiet or '--noinhibit-exec' in policy
        require(out.returncode == (0 if publish else 1) and image.exists() == publish, why)
        reports = re.findall(r"required symbol `([^']+)' not defined", out.stderr)
        require(reports == ([] if quiet else missing), why)
        require(bool(out.stderr.strip()) == bool(missing and not quiet) and 'warning:' not in out.stderr
                and 'undefined reference' not in out.stderr, why)
        if publish:
            elf = Elf(image.read_bytes())
            require(elf.type == {'exec': 2, 'pie': 3, 'shared': 3, 'partial': 1}[mode], why)
            defined = {s['name'] for s in elf.symbols(section(elf, '.symtab')) if s['shndx']}
            require(('a' in defined) == (provider in ('archive', 'object')), why)
            needed, pie = dynamic_flags(elf)
            require(pie == (mode == 'pie') and needed == (['both.so'] if provider == 'retained' else []), why)
            if mode in ('exec', 'pie'):
                executed = subprocess.run([image], cwd=root, env={'LD_LIBRARY_PATH': str(root)}, timeout=5)
                require(executed.returncode == 23, why)
    return total


def live_reference_checks(root, driver):
    """A root and an object relocation against the same missing name have independent policies."""
    checked = 0
    image = root / 'image'
    for mode, dso, ignore, warn, keep in product(('exec', 'shared', 'partial'), (False, True),
                                                  (False, True), (False, True), (False, True)):
        if dso and mode == 'partial':
            continue
        image.unlink(missing_ok=True)
        args = [*driver, '--require-defined=a', 'entry.o', 'ref.o']
        if mode == 'shared':
            args.extend(('-shared', '-z', 'defs'))
        elif mode == 'partial':
            args.append('-r')
        if dso:
            args.extend(('--no-as-needed', 'b.so'))
        if ignore:
            args.append('--unresolved-symbols=ignore-all')
        if warn:
            args.append('--warn-unresolved-symbols')
        if keep:
            args.append('--noinhibit-exec')
        out = subprocess.run([*args, '-o', image], cwd=root, capture_output=True, text=True, timeout=10)
        why = f'{args}\n{out.stderr}'
        require(out.returncode == (0 if keep else 1) and image.is_file() == keep, why)
        require(out.stderr.count("required symbol `a' not defined") == 1, why)
        ordinary = mode != 'partial' and not ignore
        require(("undefined reference to `a'" in out.stderr) == ordinary, why)
        require(('warning:' in out.stderr) == (ordinary and warn), why)
        if keep and mode == 'partial':
            elf = Elf(image.read_bytes())
            rel = section(elf, '.rela.data')
            symbols = elf.symbols(section(elf, '.symtab'))
            require(any(symbols[elf.u('QQq', off)[1] >> 32]['name'] == 'a'
                        for off in range(rel['offset'], rel['offset'] + rel['size'], rel['entsize'])), why)
        checked += 1
    return checked


def header_checks(root, driver):
    # The automatic anchor may appear in the finished ELF after BFD checked
    # the requirement. Explicit script and command-line definitions are earlier.
    script = 'PHDRS {{ text PT_LOAD {phdr}; }} SECTIONS {{ . = 0x401000; .text : {{ *(.text*) }} :text {assign} }}'
    checked = 0
    for mapped, assignment, keep in product((False, True), ('auto', 'script', 'defsym'), (False, True)):
        command_file = root / 'layout.ld'
        command_file.write_text(script.format(phdr='FILEHDR PHDRS' if mapped else '',
                                              assign='__ehdr_start = 0x4422;' if assignment == 'script' else ''))
        image = root / 'image'
        image.unlink(missing_ok=True)
        args = [*driver, '--require-defined=__ehdr_start', '--require-defined=a', '--as-needed',
                'both.so', '-T', command_file, 'entry.o', '-o', image]
        if assignment == 'defsym':
            args.append('--defsym=__ehdr_start=0x4422')
        if keep:
            args.append('--noinhibit-exec')
        out = subprocess.run(args, cwd=root, capture_output=True, text=True, timeout=10)
        why = f'{args}\n{out.stderr}'
        require(out.returncode == (0 if keep else 1) and image.exists() == keep, why)
        reports = re.findall(r"required symbol `([^']+)' not defined", out.stderr)
        require(reports == (['a', '__ehdr_start'] if assignment == 'auto' else ['a']), why)
        if keep:
            elf = Elf(image.read_bytes())
            symbol = next((s for s in elf.symbols(section(elf, '.symtab')) if s['name'] == '__ehdr_start' and s['shndx']), None)
            if assignment != 'auto':
                require(symbol and symbol['value'] == 0x4422, why)
            else:
                require(bool(symbol) == mapped, why)
        checked += 1
    return checked


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--linker', type=Path)
    args = parser.parse_args()
    if args.linker is None:
        verify_policy_harnesses(('gnu_required_symbol_occurrences',), ('forced output with repeated missing requirements',),
                                package='bald-dso-selection-policy', target='--lib')
    linker = (args.linker or build_linker()).resolve(strict=True)
    bfd, lld = shutil.which('ld.bfd'), shutil.which('ld.lld')
    require(bfd and lld, 'GNU ld and LLVM LLD are required')
    with tempfile.TemporaryDirectory(prefix='bald-required-') as tmp:
        root = Path(tmp)
        fixtures(root, bfd)
        total = 0
        for reference, is_lld in ((bfd, False), (lld, True)):
            bald = root / Path(reference).name
            bald.symlink_to(linker)
            for driver in ([reference], [bald, '--no-incremental', '--threads=1', '--no-fork']):
                total += checks(root, driver, is_lld)
                if not is_lld:
                    total += live_reference_checks(root, driver)
                    total += header_checks(root, driver)
    print(f'Verified {total} required-symbol links across four drivers.')


if __name__ == '__main__':
    main()
