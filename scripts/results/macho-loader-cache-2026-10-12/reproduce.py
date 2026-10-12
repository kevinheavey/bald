#!/usr/bin/env python3
"""Fixed-count release profiles and native latency for loader/cache fixes."""
import argparse, hashlib, json, math, os, re, statistics, struct, subprocess, sys
from pathlib import Path
ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT/'scripts'))
import bench_env, bench_exec, bench_stats
p = argparse.ArgumentParser(description=__doc__)
p.add_argument('baseline', type=Path); p.add_argument('candidate', type=Path)
p.add_argument('--baseline-revision', required=True); p.add_argument('--candidate-revision', required=True)
p.add_argument('--work-dir', type=Path, required=True); p.add_argument('--output', type=Path, required=True)
p.add_argument('--rounds', type=int, default=3000); p.add_argument('--cpu', type=int, default=0)
p.add_argument('--phase', choices=['profile', 'timing'], required=True)
a = p.parse_args(); os.sched_setaffinity(0, {a.cpu})
w = a.work_dir.resolve(); w.mkdir(parents=True, exist_ok=True)
bins = {'base':a.baseline.resolve(), 'cand':a.candidate.resolve()}
env = bench_env.controlled_environment(); env.update(RAYON_NUM_THREADS='1', BALD_CACHE='0')
def sha(path): return hashlib.sha256(Path(path).read_bytes()).hexdigest()
def run(cmd): return subprocess.run(list(map(str,cmd)),env=env,check=True,capture_output=True)
def save(): a.output.write_text(json.dumps(report,indent=2)+'\n')
def secs(d):
 out={}; off=32
 for _ in range(struct.unpack_from('<I',d,16)[0]):
  cmd,size=struct.unpack_from('<II',d,off)
  if cmd==0x19:
   for j in range(struct.unpack_from('<I',d,off+64)[0]):
    at=off+72+80*j; name=d[at:at+16].rstrip(b'\0').decode()
    out[name]=(struct.unpack_from('<Q',d,at+32)[0],struct.unpack_from('<I',d,at+48)[0],struct.unpack_from('<Q',d,at+40)[0])
  off+=size
 return out
def image_oracle(path,kind,count):
 d=path.read_bytes()
 if kind in ('strong','weak'):
  syms={line.split()[0]:int(line.split()[2],16) for line in run(['llvm-nm','-P',path]).stdout.decode().splitlines() if len(line.split())>=3}
  assert all(f'_f{i:04d}' in syms for i in range(count))
  assert secs(d)['__data'][2]==count*8
  if kind=='weak': assert struct.unpack_from('<I',d,24)[0]&0x8000
  off=32; chained=None
  for _ in range(struct.unpack_from('<I',d,16)[0]):
   cmd,size=struct.unpack_from('<II',d,off)
   if cmd==0x80000034:
    start,length=struct.unpack_from('<II',d,off+8);chained=d[start:start+length]
   off+=size
  _,data_at,_=secs(d)['__data']
  for i in range(count):
   word=struct.unpack_from('<Q',d,data_at+i*8)[0]
   if chained is None and kind=='strong':assert word==syms[f'_f{i:04d}']
   if chained is not None:
    if kind=='strong':
     assert word>>63==0 and (word&((1<<36)-1))==syms[f'_f{i:04d}']
    else:
     assert word>>63==1
     ordinal=word&0xffffff; imports_at,names_at,nrecords,fmt=struct.unpack_from('<IIII',chained,8)
     assert ordinal<nrecords and fmt==1
     packed=struct.unpack_from('<I',chained,imports_at+4*ordinal)[0];assert packed&255==253
     start=names_at+(packed>>9);end=chained.index(b'\0',start)
     assert chained[start:end]==f'_f{i:04d}'.encode()
  text=run(['llvm-objdump','--macho','--exports-trie',path]).stdout.decode()
  assert all(f'_f{i:04d}' in text for i in range(count))
 if kind=='patch':
  _,at,_=secs(d)['__data']; assert struct.unpack_from('<I',d,at)[0] in (19,23)
def output(row,arm): return Path(row['argv'][arm][row['argv'][arm].index('-o')+1])
def environment(row,arm):
 e=dict(env)
 if row['route']!='fresh': e['BALD_CACHE']=str(output(row,arm).parent/'cache')
 return e
def clean(row,arm):
 directory=output(row,arm).parent
 for file in directory.iterdir():
  if file.is_file(): file.unlink()
def prepare(row,arm,variant):
 if row['route'] in ('fresh','cached-full','cached-nofork'): clean(row,arm)
 if row['route']=='patch':
  path=Path(row['input']); raw=bytearray(bytes.fromhex(row['original']))
  struct.pack_into('<I',raw,row['field'],19 if variant==0 else 23); path.write_bytes(raw)
def invoke(row,arm,variant,argv=None):
 prepare(row,arm,variant)
 ms,code,drained,diag=bench_exec.run(argv or row['argv'][arm],cwd=w,environment=environment(row,arm))
 assert code==0 and drained,diag
 if row['route']=='null': assert 'null-link' in diag,diag
 if row['route']=='patch': assert 'patch-link:' in diag,diag
 if row['route'] in ('fresh','cached-full','cached-nofork'): assert 'null-link' not in diag and 'patch-link:' not in diag,diag
 if 'output_sha256' in row:
  assert sha(output(row,arm))==row['output_sha256'][str(variant if row['route']=='patch' else 0)],diag
 return ms
if a.phase=='profile':
 report={'baseline_revision':a.baseline_revision,'candidate_revision':a.candidate_revision,
  'binary_sha256':{arm:{name:sha(directory/name) for name in ('bald','bald-macho','bald-dynamic')} for arm,directory in bins.items()},
  'build_recipe':'scripts/build-release.sh -p bald -p bald-macho; matched canonical releases',
  'scope':'Linux cross-link latency; warm inputs, fresh or explicitly verified cache route, one worker, equal-length binary/output paths; native Mach-O execution unavailable',
  'profile_scope':'Three whole-process --no-fork Callgrind profiles per arm, including deferred cache work; native timings use default fork for cached-full/null/patch routes',
  'cpu_affinity':sorted(os.sched_getaffinity(0)),'rounds':a.rounds,'margin_percent':1,'suite_alpha':.025,
  'follow_up':'Fresh fixed 4000-pair confirmation at alpha .025 for inconclusive rows; no pooling/early stopping.',
  'versions':{cmd:subprocess.check_output(cmd.split(),text=True).strip() for cmd in ('uname -a','rustc --version','clang --version','valgrind --version')},
  'cases':{}}
 fixtures={}
 for arch in ('arm64','x86_64'):
  for kind,count in [('strong',1),('strong',300),('weak',300)]:
   src=w/f'{arch}-{kind}-{count}.s'; obj=src.with_suffix('.o')
   source='.section __TEXT,__text,regular,pure_instructions\n'+''.join(f'.globl _f{i:04d}\n'+(f'.weak_definition _f{i:04d}\n' if kind=='weak' else '')+f'_f{i:04d}: ret\n' for i in range(count))
   source+='\n.section __DATA,__data\n.p2align 3\n'+''.join(f'.globl _p{i:04d}\n_p{i:04d}: .quad _f{i:04d}\n' for i in range(count))+'.subsections_via_symbols\n'
   src.write_text(source);run(['clang','-target',arch+'-apple-macos11','-c',src,'-o',obj]);fixtures[arch,kind,count]=obj
 def add(name,arch,kind,count,chains=False,binary='bald',route='fresh',inputs=None):
  row=report['cases'][name]={'route':route,'kind':kind,'count':count,'argv':{},'instructions':{arm:[] for arm in bins}}
  for arm,directory in bins.items():
   out=w/arm/name/'fixture.dylib'; out.parent.mkdir(parents=True,exist_ok=True)
   row['argv'][arm]=[str(directory/binary),'--stats','--threads=1']+(['--no-fork'] if route in ('fresh','cached-nofork') else [])+['-dylib','-arch',arch,'-platform_version','macos','13','13','-install_name','/usr/lib/fixture.dylib','-fixup_chains' if chains else '-no_fixup_chains',*map(str,inputs or [fixtures[arch,kind,count]]),'-o',str(out)]
  return row
 add('arm64-tiny','arm64','strong',1);add('x86_64-tiny','x86_64','strong',1)
 add('arm64-strong-chained-300','arm64','strong',300,True)
 add('arm64-weak-classic-300','arm64','weak',300)
 add('arm64-weak-chained-300','arm64','weak',300,True)
 add('x86_64-weak-chained-300','x86_64','weak',300,True)
 for arch in ('arm64','x86_64'): add(arch+'-frontend-300',arch,'strong',300,binary='bald-macho')
 consumer=w/'consumer.s';consumer.write_text('.section __TEXT,__text,regular,pure_instructions\n.globl _get\n_get: ret\n.section __DATA,__data\n.quad _f0000\n')
 run(['clang','-target','arm64-apple-macos11','-c',consumer,'-o',consumer.with_suffix('.o')])
 for chain in (False,True):
  lib=w/f'provider-{chain}.dylib'
  run(['ld64.lld','-arch','arm64','-platform_version','macos','13','13','-dylib','-install_name','/usr/lib/provider.dylib','-fixup_chains' if chain else '-no_fixup_chains','-o',lib,fixtures['arm64','strong',300]])
  add('input-dylib-'+('modern' if chain else 'classic'),'arm64','imports',1,True,inputs=[consumer.with_suffix('.o'),lib])
 for count in (1,300): add(f'cached-full-{count}','arm64','strong',count,route='cached-full')
 add('cached-nofork-300','arm64','strong',300,route='cached-nofork')
 add('cached-null-tiny','arm64','strong',1,route='null')
 patch=w/'patch.c';patch.write_text('int data=19; int get(void){return data;}\n')
 run(['clang','-target','arm64-apple-macos11','-O1','-c',patch,'-o',patch.with_suffix('.o')])
 raw=patch.with_suffix('.o').read_bytes()
 row=add('cached-patch-tiny','arm64','patch',1,route='patch',inputs=[patch.with_suffix('.o')]);row.update(input=str(patch.with_suffix('.o')),original=raw.hex(),field=secs(raw)['__data'][1])
 # Common runtime/input bookkeeping affects ELF and PE too.
 elf=w/'elf.s';elf.write_text('.globl _start\n_start: mov $60,%eax\nmov $42,%edi\nsyscall\n')
 run(['clang','-c',elf,'-o',elf.with_suffix('.o')])
 pe=w/'pe.c';pe.write_text('int entry(void){return 42;}\n');run(['clang','-target','x86_64-pc-windows-msvc','-O1','-c',pe,'-o',pe.with_suffix('.obj')])
 for label,flags,inp in [('elf-ordinary',['-static','-e','_start'],elf.with_suffix('.o')),('pe-ordinary',['-m','i386pep','-e','entry','--subsystem','console','--no-insert-timestamp'],pe.with_suffix('.obj'))]:
  row=report['cases'][label]={'route':'fresh','kind':'other','count':1,'argv':{},'instructions':{arm:[] for arm in bins}}
  for arm,directory in bins.items():
   out=w/arm/label/'fixture.exe';out.parent.mkdir(parents=True,exist_ok=True)
   row['argv'][arm]=[str(directory/'bald'),'--no-fork','--stats','--threads=1',*flags,str(inp),'-o',str(out)]
 # Establish output identities using independent cold links for both patch variants.
 for name,row in report['cases'].items():
  hashes={}
  for variant in ((0,1) if row['route']=='patch' else (0,)):
   for arm in bins:
    prepare(row,arm,variant)
    runenv=dict(env);runenv['BALD_CACHE']='0'
    argv=[*row['argv'][arm]]
    if '--no-fork' not in argv:argv.insert(1,'--no-fork')
    result=subprocess.run(argv,env=runenv,capture_output=True,text=True);assert result.returncode==0,result.stderr
    image_oracle(output(row,arm),row['kind'],row['count'])
    key=str(variant);digest=sha(output(row,arm));assert key not in hashes or hashes[key]==digest,name;hashes[key]=digest
   if name=='elf-ordinary':assert subprocess.run([str(output(row,'cand'))]).returncode==42
  row['output_sha256']=hashes
  # Profile with no-fork; initialization uses matching args so cache routes are real.
  for repeat in range(3):
   for arm in (tuple(bins) if repeat%2==0 else tuple(reversed(bins))):
    argv=list(row['argv'][arm]);
    if '--no-fork' not in argv:argv.insert(1,'--no-fork')
    if row['route'] in ('null','patch'):
     clean(row,arm)
     for v in (0,0):
      prepare(row,arm,v);r=subprocess.run(argv,env=environment(row,arm),capture_output=True,text=True);assert r.returncode==0,r.stderr
    variant=1 if row['route']=='patch' else 0;prepare(row,arm,variant)
    log=w/f'{name}-{arm}-{repeat}.cg'
    r=subprocess.run(['valgrind','--tool=callgrind',f'--callgrind-out-file={log}',*argv],env=environment(row,arm),capture_output=True,text=True)
    assert r.returncode==0,r.stderr
    if row['route']=='null':assert 'null-link' in r.stderr,r.stderr
    if row['route']=='patch':assert 'patch-link:' in r.stderr,r.stderr
    assert sha(output(row,arm))==hashes[str(variant)]
    row['instructions'][arm].append(int(re.search(r'^summary: (\d+)',log.read_text(),re.M)[1]))
  row['instruction_delta_percent']=100*(statistics.median(row['instructions']['cand'])/statistics.median(row['instructions']['base'])-1)
  print(name,'instruction delta',row['instruction_delta_percent'],flush=True);save()
 report['input_sha256']={f.name:sha(f) for f in w.iterdir() if f.is_file() and f.suffix!='.cg'};save()
else:
 report=json.loads(a.output.read_text());assert report['binary_sha256']=={arm:{name:sha(directory/name) for name in ('bald','bald-macho','bald-dynamic')} for arm,directory in bins.items()}
 report['load_start']=os.getloadavg()
 for name,row in report['cases'].items():
  if row['route'] in ('null','patch'):
   for arm in bins:
    clean(row,arm)
    for variant in ((1,1) if row['route']=='patch' else (0,0)):
     prepare(row,arm,variant);ms,code,drained,diag=bench_exec.run(row['argv'][arm],cwd=w,environment=environment(row,arm));assert code==0 and drained,diag
  orders=bench_stats.balanced_pair_orders(a.rounds,f'loader-cache:{name}:{a.rounds}')
  samples={arm:[] for arm in bins}
  for index in range(10+a.rounds):
   variant=index%2 if row['route']=='patch' else 0
   for letter in ('AB' if index<10 else orders[index-10]):
    arm='base' if letter=='A' else 'cand';ms=invoke(row,arm,variant)
    if index>=10:samples[arm].append(ms)
  logs=bench_stats.paired_log_ratios(samples['base'],samples['cand']);error=statistics.stdev(logs)/math.sqrt(len(logs))
  row.update(samples_ms=samples,pair_orders=orders,candidate_over_baseline_95ci=bench_stats.paired_ratio(samples['base'],samples['cand']),noninferiority_p_1_percent=bench_stats.t_cdf((statistics.mean(logs)-math.log(1.01))/error,len(logs)-1))
  print(name,'wall ratio',row['candidate_over_baseline_95ci'],flush=True);save()
 names=list(report['cases']);ok=bench_stats.holm([report['cases'][name]['noninferiority_p_1_percent'] for name in names],alpha=.025)
 report['noninferiority']={'cleared':[name for name,passed in zip(names,ok) if passed],'inconclusive':[name for name,passed in zip(names,ok) if not passed]};report['load_end']=os.getloadavg();save()
