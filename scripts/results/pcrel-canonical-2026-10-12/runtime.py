"""Compare real-loader pointer identity and callbacks against frozen release pairs."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import resource
import subprocess

p = argparse.ArgumentParser(description=__doc__)
p.add_argument('baseline', type=Path)
p.add_argument('candidate', type=Path)
p.add_argument('--tools', type=Path, required=True)
p.add_argument('--runtime-root', type=Path, required=True)
p.add_argument('--work-dir', type=Path, required=True)
p.add_argument('--output', type=Path, required=True)
a = p.parse_args()
a.work_dir.mkdir(parents=True, exist_ok=True)
fixtures = Path(__file__).resolve().parents[3] / 'crates/bald/tests/pcrel_canonical'
env = os.environ.copy()
for key in ['LD_PRELOAD', 'LD_LIBRARY_PATH', 'LD_BIND_NOW', 'BALD_CACHE', 'RAYON_NUM_THREADS']:
    env.pop(key, None)
tool_env = dict(env, LD_LIBRARY_PATH=str(a.tools / 'usr/lib/x86_64-linux-gnu'))
sha = lambda path: hashlib.sha256(path.read_bytes()).hexdigest()
report = {'binaries': {name: sha(binary) for name, binary in [('base', a.baseline), ('cand', a.candidate)]}, 'inputs': {}, 'rows': []}

def run(argv, environment=env):
    out = subprocess.run(list(map(str, argv)), env=environment, capture_output=True, text=True, timeout=15,
        preexec_fn=lambda: resource.setrlimit(resource.RLIMIT_CORE, (0, 0)))
    return out

def checked(argv, environment=env):
    out = run(argv, environment)
    assert out.returncode == 0, (argv, out)

for tag, target, loader, sysroot in [
    ('i386', 'i386-linux-gnu', '/lib/ld-linux.so.2', Path('/')),
    ('arm', 'armv7-linux-gnueabihf', '/lib/ld-linux-armhf.so.3', a.runtime_root / 'sysroot-arm/usr/arm-linux-gnueabihf'),
    ('m68k', 'm68k-linux-gnu', '/lib/ld.so.1', a.runtime_root / 'sysroot-m68k/usr/m68k-linux-gnu'),
    ('sh4', 'sh4-linux-gnu', '/lib/ld-linux.so.2', a.runtime_root / 'sysroot-sh4/usr/sh4-linux-gnu'),
]:
    client = a.work_dir / f'{tag}-client.o'
    provider = a.work_dir / f'{tag}-provider.o'
    if tag in ['m68k', 'sh4']:
        assembler = a.tools / f'usr/bin/{tag}-linux-gnu-as'
        checked([assembler, *(['--isa=sh4'] if tag == 'sh4' else []), fixtures / f'{tag}.s', '-o', client], tool_env)
    else:
        checked(['clang', f'--target={target}', '-c', fixtures / f'{tag}.s', '-o', client])
    if tag == 'sh4':
        checked([assembler, '--isa=sh4', fixtures / 'provider-sh4.s', '-o', provider], tool_env)
    else:
        source = a.work_dir / f'{tag}-provider.c'
        source.write_text('int func(void) { return 42; }\nvoid *address(void) { return func; }\n')
        checked(['clang', f'--target={target}', '-fPIC', '-c', source, '-o', provider])
    reference = a.tools / f'usr/bin/{tag}-linux-gnu-ld' if tag in ['m68k', 'sh4'] else Path('ld.lld')
    reference_env = tool_env if tag in ['m68k', 'sh4'] else env
    library = a.work_dir / f'lib{tag}.so'
    checked([reference, '-shared', '-soname', library.name, provider, '-o', library], reference_env)
    for path in [client, provider, library]:
        report['inputs'][path.name] = sha(path)
    modes = ['--no-pie'] if tag == 'i386' else ['--no-pie', '-pie']
    for mode in modes:
        for arm, linker in [('base', a.baseline), ('cand', a.candidate), ('reference', reference)]:
            output = a.work_dir / f'{tag}-{mode}-{arm}.elf'
            checked([linker, *(['--no-fork', '--threads=1'] if arm != 'reference' else []), mode,
                f'--dynamic-linker={loader}', '-rpath', a.work_dir, client, library, '-o', output],
                reference_env if arm == 'reference' else env)
            for eager in [False, True]:
                out = run([f'qemu-{tag}-static', *(['-E', 'LD_BIND_NOW=1'] if eager else []), '-L', sysroot, output])
                report['rows'].append(dict(target=tag, mode=mode, arm=arm, eager=eager,
                    result=out.returncode, expected=1 if arm == 'base' else 42,
                    output_sha256=sha(output), stderr=out.stderr))
                assert out.returncode == (1 if arm == 'base' else 42), report['rows'][-1]
    print(tag, 'loader comparisons passed', flush=True)
a.output.write_text(json.dumps(report, indent=2) + '\n')
