"""Verify original argv[0] routes in both executables, directly and through @files."""
import hashlib
import json
import os
from pathlib import Path
import struct
import subprocess
import tempfile

ROOT = Path('/workspace/bench-cloud/args-copy-removal-2026-10-11')
env = dict(os.environ, BALD_CACHE='0')
rows = []

def run(command, **kwargs):
    p = subprocess.run(list(map(str, command)), env=env, capture_output=True,
                       text=True, timeout=60, **kwargs)
    assert p.returncode == 0, (command, p.stderr)

with tempfile.TemporaryDirectory(prefix='bald-copy-routing-') as d:
    root = Path(d)
    source = root/'answer.c'
    source.write_text('int answer(void) { return 42; }\n')
    wasm = root/'answer-wasm.o'
    coff = root/'answer-coff.obj'
    run(['clang', '--target=wasm32', '-O2', '-c', source, '-o', wasm])
    run(['clang', '--target=x86_64-pc-windows-msvc', '-O2', '-c', source, '-o', coff])
    for binary_name in ['bald', 'bald-dynamic']:
        for route in ['explicit-wasm', 'wasm-ld', 'bald-wasm', 'mingw', 'lld-link']:
            output = root/('answer.wasm' if 'wasm' in route else 'answer.dll')
            if 'wasm' in route:
                program = {'explicit-wasm': 'bald', 'wasm-ld': '/tools/wasm-ld',
                           'bald-wasm': '/tools/bald-wasm'}[route]
                args = (['--wasm'] if route == 'explicit-wasm' else []) + [
                    '--no-entry', '--export=answer', str(wasm), '-o', str(output)]
            elif route == 'mingw':
                program = '/tools/x86_64-w64-mingw32-ld'
                args = ['--no-fork', '--threads=1', '-shared', '-heap', '0x200000',
                        '-base-file', str(root/'answer.base'), str(coff),
                        '/export:answer', '-o', str(output)]
            else:
                program = '/tools/LlD-LiNk.ExE'
                args = ['--no-fork', '--threads=1', '-dll', '-nodefaultlib', '-noentry',
                        '/export:answer', '-out:'+str(output), str(coff)]
            for mode in ['direct', 'response']:
                rsp = root/'link.rsp'
                rsp.write_text('\n'.join('"'+x.replace('\\', '\\\\').replace('"', '\\"')+'"'
                                         for x in args)+'\n')
                argv = args if mode == 'direct' else ['@'+str(rsp)]
                hashes = {}
                for arm, directory in [('before', '/workspace/bench-cloud/followup-install-root/bin'),
                                       ('after', '/workspace/bald/target/release')]:
                    run([program, *argv], executable=str(Path(directory)/binary_name))
                    data = output.read_bytes()
                    if 'wasm' in route:
                        assert data.startswith(b'\0asm\x01\0\0\0')
                        assert b'\x41\x2a\x0b' in data
                    else:
                        pe = struct.unpack_from('<I', data, 0x3c)[0]
                        assert data[pe:pe+4] == b'PE\0\0'
                        assert b'\xb8\x2a\0\0\0\xc3' in data
                        if route == 'mingw':
                            assert struct.unpack_from('<H', data, pe+24)[0] == 0x20b
                            assert struct.unpack_from('<Q', data, pe+24+88)[0] == 0x200000
                            assert (root/'answer.base').exists()
                    hashes[arm] = hashlib.sha256(data).hexdigest()
                    output.unlink()
                assert hashes['before'] == hashes['after'], (binary_name, route, mode, hashes)
                rows.append(dict(binary=binary_name, route=route, mode=mode, hashes=hashes))
                print(binary_name, route, mode, 'identical', flush=True)
(ROOT/'routing.json').write_text(json.dumps(dict(status='passed', verified_links=40, checks=rows), indent=2)+'\n')
