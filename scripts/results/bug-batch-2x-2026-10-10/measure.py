from pathlib import Path
import ctypes, hashlib, json, math, os, platform, re, statistics, subprocess, sys
ROOT=Path('/root/projects/bald');sys.path.insert(0,str(ROOT/'scripts'))
import bench_env, bench_exec, bench_manifest, bench_stats
BASE=ROOT/'target/bug-batch-2x';record=ROOT/'scripts/results/bug-batch-2x-2026-10-10';record.mkdir(parents=True,exist_ok=True)
manifest=json.loads((BASE/'manifest.json').read_text());env=bench_env.cold_link_environment()
builds={'before':Path('/tmp/bald-2x-baseline'),'after':ROOT/'target/release/bald'}
def sha(path): return hashlib.sha256(Path(path).read_bytes()).hexdigest()
def assert_idle():
    commands=subprocess.check_output(['ps','-eo','comm='],text=True).splitlines()
    bad=[c.strip() for c in commands if c.strip() in {'rustc','clang','clang++','cc1','cc1plus','gcc','g++','ld.lld','lld-link'}]
    if bad: raise RuntimeError(f'Compiler interference: {bad}')
def verify(c):
    out=c['output'];fmt=c['format']
    if fmt.startswith('elf') and fmt!='elf32':
        function='consumer' if fmt=='elf-dso' else 'step0'
        code='import ctypes,sys; l=ctypes.CDLL(sys.argv[1]); f=getattr(l,sys.argv[2]); f.argtypes=[ctypes.c_int]; f.restype=ctypes.c_int; assert f(7)==507'
        subprocess.run([sys.executable,'-I','-c',code,out,function],check=True,env=env)
    elif fmt=='wasm':
        subprocess.run(['/tmp/bald-wasm-validate',out],check=True)
    else:
        subprocess.run(['llvm-readobj','--file-headers','--sections',out],check=True,stdout=subprocess.DEVNULL,stderr=subprocess.PIPE)
        if fmt in ('macho','pe'):
            expected={f'step{i}' for i in range(manifest['objects'])}
            expected.update(f'extra{i}_{j}' for i in range(manifest['objects']) for j in range(manifest['extra_functions']))
            if fmt=='pe':
                text=subprocess.check_output(['llvm-readobj','--coff-exports',out],text=True)
                found=set(re.findall(r'Name: ((?:step\d+|extra\d+_\d+))\b',text))
            else:
                text=subprocess.check_output(['llvm-nm','--extern-only','--defined-only',out],text=True)
                found=set(re.findall(r'\b_((?:step\d+|extra\d+_\d+))\b',text))
            assert found==expected
report={'scope':'synthetic regression gate; not the canonical scorecard','baseline_commit':'f9ff54338ac9fd8947f0647c1fed8b29731db13f','after_commit':subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip(),'build_command':'scripts/build-release.sh -p bald','builds':{k:{'path':str(v),'sha256':sha(v)} for k,v in builds.items()},'host':platform.platform(),'host_controls':bench_manifest.linux_host_controls(),'load_start':os.getloadavg(),'filesystem':subprocess.check_output(['findmnt','-T',str(BASE),'-no','FSTYPE'],text=True).strip(),'disk_free_bytes':os.statvfs(BASE).f_bavail*os.statvfs(BASE).f_frsize,'environment':{k:env[k] for k in ('BALD_CACHE','LANG','LC_ALL','TZ')},'fork':'default, both arms','regime':'warm inputs; fresh disk-backed outputs; four warmup pairs; 240 balanced rounds, each AB then BA','estimand':'before/after geometric mean, Student-t interval of paired log ratios; 1% practical margin','cases':[]}
assert report['disk_free_bytes']>20*1024**3
identities={}
for c in manifest['cases']:
    assert_idle();out=Path(c['output']);inputs=set()
    for arm,binary in builds.items():
        code,diagnostic,opened=bench_manifest.trace_command_inputs([str(binary),*c['command']],cwd=ROOT,environment=env,trace=BASE/f"{c['format']}-{arm}.strace",excluded=[out])
        if code: raise RuntimeError(diagnostic)
        inputs.update(opened);verify(c)
    identities.update(bench_manifest.file_identities(inputs))
    sample={'before':[],'after':[]};balanced={'before':[],'after':[]};digest=None
    for pair in range(484):
        hashes={}
        for arm in (['before','after'] if pair%2==0 else ['after','before']):
            assert_idle()
            bench_exec.remove_output(out)
            ms,code,drained,diagnostic=bench_exec.run([str(builds[arm]),*c['command']],cwd=ROOT,environment=env)
            if code or not drained: raise RuntimeError(diagnostic)
            hashes[arm]=sha(out)
            if pair>=4: sample[arm].append(ms)
        if hashes['before']!=hashes['after']: raise RuntimeError(f"Output differs for {c['format']}")
        digest=hashes['after']
        if pair>=4 and pair%2==1:
            for arm in builds: balanced[arm].append(math.sqrt(sample[arm][-2]*sample[arm][-1]))
    verify(c);assert_idle()
    ratio=bench_stats.paired_ratio(balanced['after'],balanced['before'])
    item={**c,'samples_ms':sample,'balanced_rounds_ms':balanced,'median_ms':{k:statistics.median(v) for k,v in sample.items()},'before_over_after':ratio,'verdict':bench_stats.verdict(ratio),'identical_output':True,'output_sha256':digest,'verification':'load and call native shared library' if c['format'].startswith('elf') and c['format']!='elf32' else 'wasmparser validation; no runtime execution' if c['format']=='wasm' else 'LLVM structural validation only','input_paths':sorted(str(p) for p in inputs)}
    report['cases'].append(item)
    (record/'timings.json').write_text(json.dumps(report,indent=2)+'\n')
    print(c['format'],ratio,item['verdict'],flush=True)
assert not bench_manifest.changed_file_identities(identities)
report['load_end']=os.getloadavg();report['unchanged_input_manifest']=True
(record/'timings.json').write_text(json.dumps(report,indent=2)+'\n')
(record/'inputs.json').write_text(json.dumps(identities,indent=2)+'\n')
