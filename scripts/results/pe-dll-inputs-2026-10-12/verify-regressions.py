#!/usr/bin/env python3
"""Retain and execute the direct-DLL regressions with canonical linkers."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess

p = argparse.ArgumentParser(description=__doc__)
p.add_argument('baseline', type=Path)
p.add_argument('candidate', type=Path)
p.add_argument('--work-dir', type=Path, required=True)
p.add_argument('--wine-prefix', type=Path, required=True)
p.add_argument('--output', type=Path, required=True)
a = p.parse_args()
env = dict(os.environ, WINEPREFIX=str(a.wine_prefix.resolve()), WINEDEBUG='-all', BALD_CACHE='0')
report = {'baseline_binary_sha256': hashlib.sha256(a.baseline.read_bytes()).hexdigest(), 'candidate_binary_sha256': {n: hashlib.sha256((a.candidate/n).read_bytes()).hexdigest() for n in ('bald', 'bald-pe')}, 'cases': []}

def run(argv):
    return subprocess.run(list(map(str, argv)), capture_output=True, check=True, env=env)

def wine(image):
    r = subprocess.run(['wine', str(image)], env=env, cwd=image.parent, capture_output=True, timeout=60)
    return r.returncode, r.stderr.decode(errors='replace')

for triple in ('x86_64-w64-mingw32', 'i686-w64-mingw32'):
    work = a.work_dir.resolve()/triple
    work.mkdir(parents=True, exist_ok=True)
    gcc = triple + '-gcc'
    def cc(name, text):
        source = work/(name + '.c')
        source.write_text(text)
        obj = source.with_suffix('.obj')
        run([gcc, '-O1', '-c', source, '-o', obj])
        return obj
    def dll(name, text, extra=()):
        obj = cc(name, text)
        output = work/(name + '.dll')
        run([gcc, '-shared', obj, *extra, '-Wl,--out-implib,'+str(work/(name+'.lib')), '-o', output])
        return output
    definition = work/'provider.def'
    definition.write_text('EXPORTS\na_func @9\nz_value @1 DATA\n')
    provider = dll('provider', 'int a_func(void){return 35;} int z_value=7;', [definition])
    custom = dll('custom', '__declspec(dllexport) int custom_value __attribute__((section(".custom")))=42;')
    forward = work/'forward.dll'
    run(['lld-link', '/dll', '/noentry', '/nodefaultlib', '/safeseh:no', '/export:forwarded=provider.a_func', '/out:'+str(forward), '/implib:'+str(work/'forward.lib'), cc('dummy', 'int unused(void){return 0;}')])
    inputs = [
        ('reordered', provider, 'int a_func(void); __declspec(dllimport) extern int z_value; int main(void){return a_func()+z_value;}'),
        ('forwarded', forward, 'int forwarded(void); int main(void){return forwarded()+7;}'),
        ('custom', custom, 'extern int custom_value; int main(void){return custom_value;}'),
    ]
    def tool_file(name):
        return Path(run([gcc, '-print-file-name='+name]).stdout.decode().strip())
    crt2, begin, end = map(tool_file, ('crt2.o', 'crtbegin.o', 'crtend.o'))
    emulation = 'i386pe' if triple.startswith('i686') else 'i386pep'
    def link(binary, obj, library, image, auto_import):
        argv = [str(binary), '--no-fork', '-m', emulation, '-Bdynamic', '-o', str(image), str(crt2), str(begin), '-L'+str(begin.parent), '-L'+str(crt2.parent), str(obj), str(library)]
        argv += ['-lmingw32', '-lgcc', '-lgcc_eh', '-lmoldname', '-lmingwex', '-lmsvcrt', '-lkernel32']*2
        if not auto_import:
            argv.append('--disable-auto-import')
        argv.append(str(end))
        return subprocess.run(argv, capture_output=True, env=env)
    for label, provider, text in inputs:
        obj = cc(label+'-root', text)
        row = {'target': triple, 'case': label, 'expected': 42, 'candidate_runs': []}
        image = work/(label+'-baseline.exe')
        r = link(a.baseline, obj, provider, image, label == 'custom')
        row['baseline_link_exit'] = r.returncode
        row['baseline_link_stderr'] = r.stderr.decode(errors='replace')
        if label == 'custom':
            assert r.returncode == 0, r.stderr
            row['baseline_runtime_exit'], row['baseline_runtime_stderr'] = wine(image)
            assert row['baseline_runtime_exit'] != 42
        else:
            assert r.returncode != 0 and ('auto-import' in row['baseline_link_stderr'] or 'undefined' in row['baseline_link_stderr'])
        for binary in ('bald', 'bald-pe'):
            for input_file in (provider, provider.with_suffix('.lib')):
                image = work/(label+'-'+binary+'-'+input_file.suffix[1:]+'.exe')
                r = link(a.candidate/binary, obj, input_file, image, label == 'custom')
                assert r.returncode == 0, r.stderr
                code, stderr = wine(image)
                assert code == 42, (triple, label, binary, input_file, code, stderr)
                row['candidate_runs'].append({'frontend': binary, 'input': input_file.suffix, 'exit': code, 'image_sha256': hashlib.sha256(image.read_bytes()).hexdigest()})
        report['cases'].append(row)
        a.output.write_text(json.dumps(report, indent=2)+'\n')
        print(triple, label, 'baseline fails; all four candidate controls return 42', flush=True)
