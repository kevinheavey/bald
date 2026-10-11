#!/usr/bin/env python3
"""Fixed-count matched release benchmarks for exception-aware Mach-O ICF.

Linux cross links, not native macOS runtime measurements. Build both arms
using scripts/build-release.sh -p bald. Valid fixtures must fold identically.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib,json,math,os,re,statistics,subprocess,sys
from pathlib import Path
ROOT=Path(__file__).resolve().parents[3]
sys.path.insert(0,str(ROOT/'scripts'))
import bench_env,bench_exec,bench_stats
parser=argparse.ArgumentParser()
parser.add_argument('baseline',type=Path)
parser.add_argument('candidate',type=Path)
parser.add_argument('--baseline-revision',required=True)
parser.add_argument('--candidate-revision',required=True)
parser.add_argument('--rounds',type=int,default=500)
parser.add_argument('--case')
parser.add_argument('--output',type=Path,default=Path(__file__).with_name('measurements.raw.json'))
args=parser.parse_args()
work=Path('/tmp/bald-macho-icf-eh-perf'); work.mkdir(exist_ok=True)
bins=dict(zip(('base','cand'),(args.baseline.resolve(),args.candidate.resolve())))
env=bench_env.controlled_environment(); env['RAYON_NUM_THREADS']='1'; env['BALD_CACHE']='0'
sha=lambda path:hashlib.sha256(Path(path).read_bytes()).hexdigest()
def fixture(task):
 kind,index=task
 directory=work/kind; directory.mkdir(exist_ok=True)
 src=directory/f'f{index}.cpp'; obj=src.with_suffix('.o')
 header='struct A { int value; }; void may_throw(int);\n' if kind.startswith('eh') else ''
 body='try { may_throw(x); } catch(const A &v) { return v.value; } ' if header else ''
 factor=index+1 if kind=='eh-unique' else 3
 source=header+f'__attribute__((visibility("hidden"))) int f{index}(int x) {{ {body} return x*{factor}+1; }}\n'
 if not obj.exists() or not src.exists() or src.read_text()!=source:
  src.write_text(source)
  subprocess.run(['clang++','-target','arm64-apple-macos11','-O2','-c',str(src),'-o',str(obj)],check=True,capture_output=True)
 return kind,obj
fixtures={kind:[] for kind in ('plain','eh-clones','eh-unique')}
with ThreadPoolExecutor(max_workers=8) as pool:
 for kind,obj in pool.map(fixture,[(kind,i) for kind in fixtures for i in range(300)]): fixtures[kind].append(obj)
combined=work/'eh-combined'; combined.mkdir(exist_ok=True)
source='struct A { int value; }; void may_throw(int);\n'+''.join(
 f'__attribute__((visibility("hidden"))) int f{i}(int x) {{ try {{ may_throw(x); }} catch(const A &v) {{ return v.value; }} return x*3+1; }}\n' for i in range(300))
src=combined/'combined.cpp'; obj=src.with_suffix('.o')
if not obj.exists() or not src.exists() or src.read_text()!=source:
 src.write_text(source)
 subprocess.run(['clang++','-target','arm64-apple-macos11','-O2','-c',str(src),'-o',str(obj)],check=True,capture_output=True)
fixtures['eh-combined']=[obj]
cases={'cold-plain-300' :('plain',300,[]),'all-plain-tiny':('plain',3,['--icf=all']),
       'all-plain-300':('plain',300,['--icf=all']),'dedup-plain-300':('plain',300,['-O1']),
       'all-eh-clones-300':('eh-clones',300,['--icf=all']),
       'dedup-eh-clones-300':('eh-clones',300,['-O1']),
       'all-eh-unique-300':('eh-unique',300,['--icf=all']),
       'all-eh-combined-300':('eh-combined',1,['--icf=all']),
       'dedup-eh-combined-300':('eh-combined',1,['-O1'])}
if args.case: cases={args.case:cases[args.case]}
r={'baseline_revision':args.baseline_revision,'candidate_revision':args.candidate_revision,
   'build_recipe':'scripts/build-release.sh -p bald; matched plain release builds',
   'build_sha256':{arm:sha(path) for arm,path in bins.items()},
   'scope':'Linux arm64 Mach-O cross links; full links, warm inputs, --no-fork, one Rayon worker',
   'verification':'All benchmark fixtures are valid same-type handlers or ordinary code; output equality and fold-address oracles required in both arms.',
   'platform':subprocess.check_output(['uname','-a'],text=True).strip(),
   'rustc':subprocess.check_output(['rustc','--version'],text=True).strip(),
   'filesystem':subprocess.check_output(['findmnt','-T',str(work),'-n','-o','FSTYPE'],text=True).strip(),
   'input_sha256':{str(path):sha(path) for objs in fixtures.values() for path in objs},
   'rounds':args.rounds,'suite_alpha':0.025,'margin_percent':1,'load_start':os.getloadavg(),'cases':{}}
def save(): args.output.write_text(json.dumps(r,indent=2)+'\n')
def commands(name,kind,count,flags):
 argv={}
 for arm in bins:
  directory=work/arm/name; directory.mkdir(parents=True,exist_ok=True)
  argv[arm]=[str(bins[arm]),'--no-fork','--stats','-dylib','-arch','arm64','-platform_version','macos','14','14',
             '-undefined','dynamic_lookup','-install_name','/usr/lib/fixture.dylib','-o',str(directory/'fixture.dylib'),
             *flags,*map(str,fixtures[kind][:count])]
 return argv
def output(name,arm): return work/arm/name/'fixture.dylib'
def run(name,arm,argv):
 bench_exec.remove_output(output(name,arm))
 ms,code,drained,diagnostic=bench_exec.run(argv,cwd=work,environment=env)
 assert code==0 and drained,diagnostic
 assert 'null-link' not in diagnostic and 'patch-link:' not in diagnostic,diagnostic
 return ms
# Complete instruction profiling and fold oracles before any timed pairs.
for name,(kind,count,flags) in cases.items():
 argv=commands(name,kind,count,flags)
 row=r['cases'][name]={'argv':argv,'instructions':{arm:[] for arm in bins}}
 for repeat in range(3):
  for arm in (tuple(bins) if repeat%2==0 else tuple(reversed(bins))):
   log=work/f'{name}-{arm}.cg'
   result=subprocess.run(['taskset','-c',str(min(os.sched_getaffinity(0))),'valgrind','--tool=callgrind','--fair-sched=yes',f'--callgrind-out-file={log}',*argv[arm]],cwd=work,env=env,capture_output=True,text=True)
   assert result.returncode==0,result.stderr
   row['instructions'][arm].append(int(re.search(r'^summary: (\d+)',log.read_text(),re.M)[1]))
 for arm in bins:
  syms=subprocess.check_output(['llvm-nm','-P','--defined-only',str(output(name,arm))],text=True)
  addresses=[int(line.split()[2],16) for line in syms.splitlines() if re.match(r'__Z\d+f\d+i ',line)]
  assert len(addresses)==(300 if kind=='eh-combined' else count),(name,len(addresses))
  assert len(set(addresses))==(count if kind=='eh-unique' or not flags else 1),(name,len(set(addresses)))
 assert sha(output(name,'base'))==sha(output(name,'cand')),name
 row['output_sha256']=sha(output(name,'base'))
 row['instruction_delta_percent']=100*(statistics.median(row['instructions']['cand'])/statistics.median(row['instructions']['base'])-1)
 print(name,'instruction delta',row['instruction_delta_percent'],flush=True); save()
for name,row in r['cases'].items():
 orders=bench_stats.balanced_pair_orders(args.rounds,f'icf-exceptions:{name}:{args.rounds}')
 samples={arm:[] for arm in bins}
 for index in range(10+args.rounds):
  for letter in ('AB' if index<10 else orders[index-10]):
   arm='base' if letter=='A' else 'cand'
   ms=run(name,arm,row['argv'][arm])
   assert sha(output(name,arm))==row['output_sha256'],name
   if index>=10:samples[arm].append(ms)
 logs=bench_stats.paired_log_ratios(samples['base'],samples['cand'])
 error=statistics.stdev(logs)/math.sqrt(len(logs))
 p=bench_stats.t_cdf((statistics.mean(logs)-math.log(1.01))/error,len(logs)-1)
 row.update(samples_ms=samples,pair_orders=orders,candidate_over_baseline_95ci=bench_stats.paired_ratio(samples['base'],samples['cand']),noninferiority_p_1_percent=p)
 print(name,'wall ratio and CI',row['candidate_over_baseline_95ci'],flush=True); save()
names=list(r['cases']); cleared=bench_stats.holm([r['cases'][name]['noninferiority_p_1_percent'] for name in names],alpha=0.025)
r['noninferiority']={'cleared':[name for name,ok in zip(names,cleared) if ok],'inconclusive':[name for name,ok in zip(names,cleared) if not ok],
                    'follow_up':'Use fresh fixed-count samples at suite alpha 0.025, no pooling or early stopping.'}
r['load_end']=os.getloadavg(); save()
