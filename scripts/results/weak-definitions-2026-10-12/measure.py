"""Fixed paired latency and instruction qualification of weak-definition handling."""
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
 targets=[('ppc32','powerpc','li 3,0\nli 0,1\nsc\n','R_PPC_REL14','0x41820000','blr\n'),('sparc64','sparc64','mov 0,%o0\nmov 1,%g1\nta 0x6d\n','R_SPARC_WPLT30','0x40000000','retl\nnop\n'),('la32','loongarch32','ori $a0,$zero,0\nori $a7,$zero,93\nsyscall 0\n','R_LARCH_B16','0x58000000','jr $ra\n'),('la64','loongarch64','ori $a0,$zero,0\nori $a7,$zero,93\nsyscall 0\n','R_LARCH_B16','0x58000000','jr $ra\n')]
 kinds=['tiny','strong-dense','weak-defined-dense','weak-undefined-dense','weak-zero-dense','weak-branches','undefined-branches','strong-tls']
 for tag,target,start,branch,opcode,ret in targets:
  for kind in kinds:
   count=1 if kind=='tiny'else 4096 if kind in ['weak-branches','undefined-branches']else 8192 if kind=='strong-tls'else 16384
   name=tag+'-'+kind;src=a.work_dir/(name+'.s');obj=src.with_suffix('.o')
   weak=kind.startswith('weak')or kind in ['tiny','undefined-branches'];tls=kind=='strong-tls';branches=kind.endswith('branches')
   symbol='func'if branches else 'data'
   declaration=('.weak 'if weak else '.globl ')+symbol+'\n.type '+symbol+(','+'@tls_object'if tls else ',@function'if branches else ',@object')+'\n'
   if branches:fields=(f'.reloc .,{branch},func\n.long {opcode}\n')*count
   elif tls:
    pairs={'ppc32':'.reloc .,R_PPC_TPREL16_HA,data\n.short 0\n.reloc .,R_PPC_TPREL16_LO,data\n.short 0\n','sparc64':'.reloc .,R_SPARC_TLS_LE_HIX22,data\n.long 0x05000000\n.reloc .,R_SPARC_TLS_LE_LOX10,data\n.long 0x8410a000\n','la32':'.reloc .,R_LARCH_TLS_LE_HI20,data\n.long 0x1400000c\n.reloc .,R_LARCH_TLS_LE_LO12,data\n.long 0x0380018c\n','la64':'.reloc .,R_LARCH_TLS_LE_HI20,data\n.long 0x1400000c\n.reloc .,R_LARCH_TLS_LE_LO12,data\n.long 0x0380018c\n'}
    fields=pairs[tag]*count
   else:fields='.long data\n'*count
   definition=''
   if kind not in ['weak-undefined-dense','undefined-branches']:
    if kind in ['tiny','weak-zero-dense']:definition='.globl data\n.type data,@object\n.set data,0\n'
    elif branches:definition='.text\n.globl func\n.type func,@function\nfunc:'+ret
    elif tls:definition='.section .tdata,"awT",@progbits\n.p2align 3\n.space 64\n.globl data\n.type data,@tls_object\n.size data,4\ndata:.long 42\n'
    else:definition='.data\n.globl data\n.type data,@object\n.size data,4\ndata:.long 42\n'
   src.write_text('.text\n.globl _start\n_start:\n'+start+declaration+(''if branches else '.section .rodata\n')+fields)
   provider=a.work_dir/(name+'-def.s');provider.write_text(definition);provider_obj=provider.with_suffix('.o')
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
  orders=bench_stats.balanced_pair_orders(a.rounds,f'weak-definitions:{name}:{a.rounds}');samples={arm:[]for arm in bins};row['copy_blocks']=[]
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
