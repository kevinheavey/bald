import subprocess,sys,time
from pathlib import Path
sys.path.insert(0,'/home/user/bald-lo/scripts')
from bench_env import cold_link_environment
from bench_exec import run,remove_output
folder=Path('/home/user/bald-arm-arena-evidence')
binary=Path('/home/user/bald-prefetch-evidence/bald-final-forced')
while not binary.exists(): time.sleep(2)
cwd='/home/user/reference/large-cpp/bench/libmergedlo.so-release'
out=folder/'profile-fresh.out'
env=cold_link_environment()
if len(sys.argv)>1:
 for i in range(12):
  remove_output(str(out))
  ms,code,drained,_=run([str(binary),'@rsp','-o',str(out)],cwd=cwd,environment=env)
  assert code==0 and drained
  print(i,ms,flush=True)
else:
 remove_output(str(out))
 ms,code,drained,_=run([str(binary),'@rsp','-o',str(out),'--stats','--time-trace='+str(folder/'fresh-trace.json')],cwd=cwd,environment=env)
 assert code==0 and drained
 subprocess.run(['perf','record','-F','199','--call-graph','dwarf,8192','-o',str(folder/'fresh-calls.perf'),'--',sys.executable,__file__,'samples'],check=True)
remove_output(str(out))
