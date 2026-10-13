"""Fixed paired latency and instruction qualification of AArch64 address-field validation."""
import argparse,hashlib,json,math,os,re,shutil,statistics,subprocess,sys
from pathlib import Path
ROOT=Path(__file__).resolve().parents[3]
sys.path.insert(0,str(ROOT/'scripts'))
import bench_env
import bench_exec
import bench_stats
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('baseline',type=Path);p.add_argument('candidate',type=Path)
p.add_argument('--work-dir',type=Path,required=True);p.add_argument('--output',type=Path,required=True)
p.add_argument('--phase',choices=['profile','timing'],required=True);p.add_argument('--rounds',type=int,default=2000)
p.add_argument('--cpu',type=int,default=0);p.add_argument('--cases',nargs='+')
a=p.parse_args();os.sched_setaffinity(0,{a.cpu});a.work_dir.mkdir(parents=True,exist_ok=True)
env=bench_env.cold_link_environment();env['RAYON_NUM_THREADS']='1'
bins={'base':a.baseline.resolve(),'cand':a.candidate.resolve()}
def sha(path):return hashlib.sha256(path.read_bytes()).hexdigest()
def run(argv):return subprocess.run(list(map(str,argv)),env=env,capture_output=True,text=True,check=True,timeout=120)
def save():a.output.write_text(json.dumps(report,indent=2)+'\n')
def invoke(row,arm):
 Path(row['output'][arm]).unlink(missing_ok=True)
 ms,code,drained,error=bench_exec.run(row['argv'][arm],cwd=a.work_dir,environment=env)
 assert code==0 and drained,error
 assert sha(Path(row['output'][arm]))==row['output_sha256']
 return ms
if a.phase=='profile':
 report={'binary_sha256':{arm:{n:sha(d/n)for n in ['bald','bald-dynamic']}for arm,d in bins.items()},'cpu':a.cpu,'rounds':a.rounds,'margin_percent':1,'suite_alpha':.025,'follow_up':'Fresh fixed 4000 pairs for inconclusive cells; no pooling or early stopping.','scope':'Valid static outputs with identical hashes, warm inputs, fresh disk outputs, one worker, no fork, cache disabled, five copied release pairs per 2000 pairs.','cases':{}}
 targets=[('a64','aarch64'),('a64be','aarch64_be')]
 forms=[('mov0','R_AARCH64_MOVW_UABS_G0','movz x17,0',65535),('mov1','R_AARCH64_MOVW_UABS_G1','movz x17,0,lsl 16',0xffffffff),('mov2','R_AARCH64_MOVW_UABS_G2','movz x17,0,lsl 32',0xffffffffffff),('ldst16','R_AARCH64_LDST16_ABS_LO12_NC','ldrh w17,[x3]',4094),('ldst32','R_AARCH64_LDST32_ABS_LO12_NC','ldr w17,[x3]',4092),('ldst64','R_AARCH64_LDST64_ABS_LO12_NC','ldr x17,[x3]',4088),('ldst128','R_AARCH64_LDST128_ABS_LO12_NC','ldr q17,[x3]',4080),('unchecked','R_AARCH64_MOVW_UABS_G0_NC','movz x17,0',0x123456789abcdef0),('tiny','R_AARCH64_MOVW_UABS_G0','movz x17,0',65535)]
 for tag,target in targets:
  for kind,reloc,insn,value in forms:
   count=1 if kind=='tiny'else 8192
   name=tag+'-'+kind;src=a.work_dir/(name+'.s');obj=src.with_suffix('.o')
   src.write_text('.text\n.globl _start\n_start:mov x0,0\nmov x8,93\nsvc 0\n'+(f'.reloc .,{reloc},value\n{insn}\n')*count)
   provider=a.work_dir/(name+'-def.s');provider.write_text(f'.globl value\n.set value,{value}\n');provider_obj=provider.with_suffix('.o')
   for s,o in [(src,obj),(provider,provider_obj)]:run(['clang',f'--target={target}-linux-gnu','-c',s,'-o',o])
   row=report['cases'][name]={'argv':{},'output':{},'instructions':{arm:[]for arm in bins}}
   for arm,directory in bins.items():
    out=a.work_dir/arm/(name+'.elf');out.parent.mkdir(exist_ok=True);row['output'][arm]=str(out)
    row['argv'][arm]=[str(directory/'bald'),'--no-fork','--threads=1','-static',str(obj),str(provider_obj),'-o',str(out)]
    run(row['argv'][arm]);digest=sha(out)
    assert 'output_sha256'not in row or digest==row['output_sha256'],name
    row['output_sha256']=digest
   for repeat in range(3):
    for arm in (list(bins)if repeat%2==0 else list(reversed(bins))):
     log=a.work_dir/f'{name}-{arm}-{repeat}.cg';Path(row['output'][arm]).unlink(missing_ok=True)
     run(['valgrind','--tool=callgrind',f'--callgrind-out-file={log}',*row['argv'][arm]])
     assert sha(Path(row['output'][arm]))==row['output_sha256']
     row['instructions'][arm].append(int(re.search(r'^summary: (\d+)',log.read_text(),re.M)[1]))
   row['instruction_delta_percent']=100*(statistics.median(row['instructions']['cand'])/statistics.median(row['instructions']['base'])-1)
   print(name,row['instruction_delta_percent'],flush=True);save()
 report['input_sha256']={f.name:sha(f)for f in a.work_dir.glob('*.o')};save()
else:
 report=json.loads(a.output.read_text());assert report['binary_sha256']=={arm:{n:sha(d/n)for n in ['bald','bald-dynamic']}for arm,d in bins.items()}
 if a.cases:report['cases']={n:r for n,r in report['cases'].items()if n in a.cases};assert len(report['cases'])==len(a.cases)
 report['rounds']=a.rounds;report['load_start']=os.getloadavg()
 for name,row in report['cases'].items():
  orders=bench_stats.balanced_pair_orders(a.rounds,f'aarch64-fields:{name}:{a.rounds}');samples={arm:[]for arm in bins};row['copy_blocks']=[]
  for pair,order in enumerate(orders):
   if pair%400==0:
    copies={}
    for arm,directory in bins.items():
     clone=a.work_dir/'copies'/name/str(pair//400)/arm;clone.mkdir(parents=True,exist_ok=True)
     for n in ['bald','bald-dynamic']:
      shutil.copyfile(directory/n,clone/n);(clone/n).chmod(0o755);assert sha(clone/n)==report['binary_sha256'][arm][n]
     row['argv'][arm][0]=str(clone/'bald');copies[arm]=str(clone)
    row['copy_blocks'].append({'start_pair':pair,'directories':copies})
    for _ in range(10):
     for arm in bins:invoke(row,arm)
   for letter in order:
    arm='base'if letter=='A'else'cand';samples[arm].append(invoke(row,arm))
  logs=bench_stats.paired_log_ratios(samples['base'],samples['cand']);se=statistics.stdev(logs)/math.sqrt(len(logs))
  row.update(samples_ms=samples,pair_orders=orders,candidate_over_baseline_95ci=bench_stats.paired_ratio(samples['base'],samples['cand']),noninferiority_p_1_percent=bench_stats.t_cdf((statistics.mean(logs)-math.log(1.01))/se,len(logs)-1))
  print(name,row['candidate_over_baseline_95ci'],flush=True);save()
 names=list(report['cases']);cleared=bench_stats.holm([report['cases'][n]['noninferiority_p_1_percent']for n in names],alpha=.025)
 report['noninferiority']={'cleared':[n for n,ok in zip(names,cleared)if ok],'inconclusive':[n for n,ok in zip(names,cleared)if not ok]};report['load_end']=os.getloadavg();save()
