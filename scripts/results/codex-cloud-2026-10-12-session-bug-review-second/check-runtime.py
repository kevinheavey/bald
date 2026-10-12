import hashlib
import json
import os
from pathlib import Path
import resource
import shutil
import subprocess
import tempfile

ROOT = Path('/tmp/bald-second-review-static')
environment = dict(os.environ, BALD_CACHE='0')
fixed = ROOT / 'bald-dynamic'
normal = Path('/workspace/bald/target/release/bald-dynamic')
rows = []

def no_core():
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))

def execute(binary, arguments, expected, output, *, executable=None):
    output.unlink(missing_ok=True)
    result = subprocess.run([str(binary), *map(str, arguments)], executable=executable,
                            env=environment, text=True, capture_output=True,
                            timeout=45, preexec_fn=no_core)
    row = dict(binary=str(binary), executable=executable, arguments=list(map(str, arguments)),
               exit=result.returncode, stderr=result.stderr, output_exists=output.exists())
    rows.append(row)
    assert result.returncode == expected, row
    if expected == 1:
        assert 'bald-dynamic is statically linked' in result.stderr, row
        assert 'rebuild without globally forcing crt-static' in result.stderr, row
        assert not output.exists(), row
    elif expected == 0:
        assert output.exists(), row
        if output.suffix != '.dll':
            assert subprocess.run([output], timeout=10).returncode == 42, row
        else:
            assert b'\xb8\x2a\0\0\0\xc3' in output.read_bytes(), row

with tempfile.TemporaryDirectory(prefix='bald-second-review-runtime-') as directory:
    root = Path(directory)
    c = root / 'start.c'
    c.write_text('void _start(void) { __asm__ volatile("syscall" :: "a"(60), "D"(42)); __builtin_unreachable(); }\n')
    native = root / 'start.o'
    gcc_lto = root / 'start-lto.o'
    for output, extra in [(native, []), (gcc_lto, ['-flto'])]:
        subprocess.run(['gcc', '-O2', '-ffreestanding', '-fno-pie', '-c', *extra, c, '-o', output], check=True)
    ir = root / 'answer.ll'
    bc = root / 'answer.bc'
    ir.write_text('target triple = "x86_64-pc-windows-msvc"\ndefine i32 @answer() { ret i32 42 }\n')
    subprocess.run(['clang', '--target=x86_64-pc-windows-msvc', '-O2', '-c', '-flto', ir, '-o', bc], check=True)
    pair = root / 'pair'
    pair.mkdir()
    shutil.copyfile('/workspace/bald/target/release/bald', pair / 'bald')
    shutil.copyfile(fixed, pair / 'bald-dynamic')
    for p in pair.iterdir(): p.chmod(0o755)
    renamed = root / 'renamed-linker'
    shutil.copyfile(fixed, renamed)
    renamed.chmod(0o755)
    for binary in [normal, fixed, pair / 'bald', renamed]:
        for flags in [['--no-fork'], []]:
            output = root / 'native'
            arguments = [*flags, '--threads=1', '-e', '_start', native, '-o', output]
            execute(binary, arguments, 0, output)
            output = root / 'gcc-lto'
            arguments = [*flags, '--threads=1', '-e', '_start', gcc_lto, '-o', output]
            execute(binary, arguments, 0 if binary == normal else 1, output)
            output = root / 'answer.dll'
            arguments = [*flags, '--threads=1', '-shared', '/nodefaultlib', '--lto-library',
                         '/workspace/tooling/llvm/usr/lib/llvm-22/lib/libLTO.so.22.1',
                         bc, '/export:answer', '-o', output]
            execute(binary, arguments, 0 if binary == normal else 1, output)
    before = ROOT / 'before/bald-dynamic'
    output = root / 'before.dll'
    arguments = ['--no-fork', '--threads=1', '-shared', '/nodefaultlib', '--lto-library',
                 '/workspace/tooling/llvm/usr/lib/llvm-22/lib/libLTO.so.22.1',
                 bc, '/export:answer', '-o', output]
    execute(before, arguments, -11, output)
    assert not output.exists()

receipts = {}
for name, path in [('fixed', fixed), ('before', ROOT / 'before/bald-dynamic'), ('normal-control', normal)]:
    headers = subprocess.check_output(['readelf', '-l', path], text=True)
    dynamic = subprocess.check_output(['readelf', '-d', path], text=True)
    static = 'INTERP' not in headers and 'NEEDED' not in dynamic
    assert static == (name != 'normal-control')
    receipts[name] = dict(path=str(path), bytes=path.stat().st_size,
                          sha256=hashlib.file_digest(path.open('rb'), 'sha256').hexdigest(),
                          static=static)
(ROOT / 'runtime.json').write_text(json.dumps(dict(status='passed', checks=rows, receipts=receipts), indent=2)+'\n')
print('Passed', len(rows), 'checks: native output, GCC/LLVM rejection, fork, primary handoff, renamed companion, prior SIGSEGV')
