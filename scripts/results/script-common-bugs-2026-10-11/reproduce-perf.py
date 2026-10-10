from pathlib import Path
import hashlib,json,math,os,re,statistics,subprocess,sys
ROOT=Path(__file__).resolve().parents[3];sys.path.insert(0,str(ROOT/'scripts'))
import bench_env,bench_exec,bench_manifest,bench_stats
BASE=ROOT/'target/script-common-perf';BASE.mkdir(exist_ok=True)
REC=ROOT/'scripts/results/script-common-bugs-2026-10-11'
builds={'before':Path(sys.argv[1]).resolve(),'after':Path(sys.argv[2]).resolve() if len(sys.argv)>2 else ROOT/'target/release/bald'}
env=bench_env.cold_link_environment()
manifest=json.loads((ROOT/'target/earlier-bug-perf/manifest.json').read_text())
normal=next(c for c in manifest['cases'] if c['format']=='elf')['command']
normal=normal[:];normal[normal.index('-o')+1]=str(BASE/'out')
include=next(c for c in manifest['cases'] if c['format']=='elf-include')['command'][:]
include[include.index('-o')+1]=str(BASE/'out')
script=BASE/'partial.ld';script.write_text('SECTIONS { .text : { *(.text*) } .data : { *(.data*) } .bss : { *(.bss*) } } answer = 42;\n')
objects=[x for x in normal if x.endswith('.o')]
small=BASE/'small.s';small.write_text('.text\n.globl step0\n.type step0,@function\nstep0: lea 500(%rdi),%eax\n ret\n.section .note.GNU-stack,\"\",@progbits\n')
subprocess.run(['as','-o',str(BASE/'small.o'),str(small)],check=True)
small_args=['-shared',str(BASE/'small.o'),'-o',str(BASE/'out')]
cases=[('elf',normal),('elf-include',include),('defsym-single',normal+['--defsym=alias=step0']),('defsym-numeric-1000',normal+[f'--defsym=absolute{i}={i}' for i in range(1000)]),('defsym-alias-1000',normal+[f'--defsym=alias{i}=step0' for i in range(1000)]),('partial-script', ['-r','-T',str(script),*objects,'-o',str(BASE/'out')])]
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
idle_checks=0
def idle(force=False):
    global idle_checks
    check = force or idle_checks % 64 == 0
    idle_checks += 1
    if not check: return
    busy=[x.strip() for x in subprocess.check_output(['ps','-eo','comm='],text=True).splitlines() if x.strip() in ('rustc','clang','clang++','cc1','gcc','ld.lld','lld-link','python3.13')]
    # This Python process is the sole allowed Python workload.
    assert busy.count('python3.13')<=1 and all(x=='python3.13' for x in busy),busy
report={'scope':'synthetic changed-path gate, not canonical scorecard','baseline_commit':subprocess.check_output(['git','rev-parse','ee4ec15f'],cwd=ROOT,text=True).strip(),'build_command':'scripts/build-release.sh -p bald','builds':{k:{'path':str(v),'sha256':sha(v)} for k,v in builds.items()},'environment':{k:env[k] for k in ('BALD_CACHE','LANG','LC_ALL','TZ')},'host_controls':bench_manifest.linux_host_controls(),'load_start':os.getloadavg(),'filesystem':subprocess.check_output(['findmnt','-T',str(BASE),'-no','FSTYPE'],text=True).strip(),'regime':'warm inputs, fresh disk outputs, default fork; 240 balanced AB/BA rounds for large links and 1000 for small links, after four warmup pairs','estimand':'before/after geometric mean and paired Student-t 95% interval; 1% margin','cases':[]}
cases.extend([('defsym-numeric-1000-small',small_args+[f'--defsym=absolute{i}={i}' for i in range(1000)]),('defsym-alias-1000-small',small_args+[f'--defsym=alias{i}=step0' for i in range(1000)])])
cases=cases[-2:]+cases[:-2]
common=BASE/'common.s';common.write_text(small.read_text()+'.comm datum,64,16\n')
subprocess.run(['as','-o',str(BASE/'common.o'),str(common)],check=True)
insert=BASE/'common-insert.ld';insert.write_text('SECTIONS { } INSERT AFTER .text;\n')
replace=BASE/'common-replace.ld';replace.write_text('SECTIONS { . = 0x1000; .text : { *(.text) } .bss : { *(COMMON) } }\n')
for name,script in [('common-insert-small',insert),('common-replace-small',replace)]:
    cases.append((name,['-shared','-T',str(script),str(BASE/'common.o'),'-o',str(BASE/'out')]))

confirmation=len(sys.argv)>3
prefix='confirmation-' if confirmation else ''
if confirmation:
    selected=set(sys.argv[3].split(','))
    assert selected <= {name for name,_ in cases}, selected
    cases=[case for case in cases if case[0] in selected]
    report['regime']='1000 balanced AB/BA rounds per confirmation workload, after four warmup pairs'
    report['confirmation_cases']=sorted(selected)
report['confirmation']=confirmation
identities={}
for name,args in cases:
    idle(force=True);out=BASE/'out';inputs=set()
    for arm,binary in builds.items():
        code,diagnostic,opened=bench_manifest.trace_command_inputs([str(binary),*args],cwd=ROOT,environment=env,trace=BASE/f'{name}-{arm}.strace',excluded=[out])
        assert code==0,diagnostic
        inputs.update(opened)
        if name!='partial-script':
            subprocess.run([sys.executable,'-I','-c','import ctypes,sys; l=ctypes.CDLL(sys.argv[1]); f=l.step0; f.argtypes=[ctypes.c_int]; f.restype=ctypes.c_int; assert f(7)==507',str(out)],check=True)
        else:subprocess.run(['llvm-readobj','--file-headers','--sections',str(out)],check=True,stdout=subprocess.DEVNULL)
    identities.update(bench_manifest.file_identities(inputs))
    instructions={}
    for arm,binary in builds.items():
        idle(force=True);bench_exec.remove_output(out)
        cg=BASE/f'{name}-{arm}.cg'
        subprocess.run(['valgrind','--tool=callgrind',f'--callgrind-out-file={cg}',str(binary),'--no-fork',*args],cwd=ROOT,env={**env,'RAYON_NUM_THREADS':'1'},check=True,stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL)
        instructions[arm]=int(re.search(r'^summary: (\d+)',cg.read_text(),re.M)[1])
    print(name,'Ir',instructions,100*(instructions['after']/instructions['before']-1),flush=True)
    assert instructions['after']/instructions['before']<=1.015,name
    samples={arm:[] for arm in builds};balanced={arm:[] for arm in builds}
    rounds=1000 if name.endswith('-small') or confirmation else 240
    for pair in range(4+2*rounds):
        hashes={}
        for arm in (('before','after') if pair%2==0 else ('after','before')):
            idle();bench_exec.remove_output(out)
            ms,code,drained,diagnostic=bench_exec.run([str(builds[arm]),*args],cwd=ROOT,environment=env)
            assert code==0 and drained,diagnostic
            hashes[arm]=sha(out)
            if pair>=4:samples[arm].append(ms)
        assert hashes['before']==hashes['after'],name
        if pair>=4 and pair%2==1:
            for arm in builds:balanced[arm].append(math.sqrt(samples[arm][-1]*samples[arm][-2]))
    ratio=bench_stats.paired_ratio(balanced['after'],balanced['before'])
    item={'name':name,'balanced_rounds':rounds,'command':args,'instructions':instructions,'instruction_delta_percent':100*(instructions['after']/instructions['before']-1),'samples_ms':samples,'balanced_rounds_ms':balanced,'median_ms':{k:statistics.median(v) for k,v in samples.items()},'before_over_after':ratio,'verdict':bench_stats.verdict(ratio),'identical_output':True,'output_sha256':sha(out),'input_paths':sorted(str(p) for p in inputs)}
    report['cases'].append(item)
    (REC/f'{prefix}timings.json').write_text(json.dumps(report,indent=2)+'\n');(REC/f'{prefix}inputs.json').write_text(json.dumps(identities,indent=2)+'\n')
    print(name,'wall',ratio,item['verdict'],flush=True)
idle(force=True)
assert not bench_manifest.changed_file_identities(identities)
assert all(sha(v)==report['builds'][k]['sha256'] for k,v in builds.items())
report['unchanged_input_manifest']=True
report['load_end']=os.getloadavg()
(REC/f'{prefix}timings.json').write_text(json.dumps(report,indent=2)+'\n')
