import subprocess,sys,json
from pathlib import Path
sys.path.insert(0,"/home/user/bald-arm-20261013/scripts")
from bench_env import cold_link_environment
from bench_exec import run,remove_output
r=Path("/home/user/bald-arm-20261013-evidence")
b=r/"bald-control"
env=cold_link_environment()
workloads=["libmergedlo.so-release","clang-release","tensorflow-debug"]
if len(sys.argv)>1:
 w=sys.argv[1];out=r/(w+"-profile.out")
 for i in range(12):
  remove_output(str(out))
  ms,code,drained,_=run([str(b),"@rsp","-o",str(out),"--no-fork"],cwd="/home/user/reference/large-cpp/bench/"+w,environment=env)
  assert code==0 and drained
  print(w,i,ms,flush=True)
 remove_output(str(out))
else:
 for w in workloads:
  out=r/(w+"-profile.out")
  remove_output(str(out))
  with (r/(w+"-stats.log")).open("w") as f:
   subprocess.run([str(b),"@rsp","-o",str(out),"--no-fork","--stats","--time-trace="+str(r/(w+"-trace.json"))],cwd="/home/user/reference/large-cpp/bench/"+w,env=env,stdout=f,stderr=f,check=True)
  remove_output(str(out))
  subprocess.run(["perf","record","-F","199","-o",str(r/(w+".perf")),"--",sys.executable,__file__,w],check=True)
  with (r/(w+"-flat.txt")).open("w") as f:
   subprocess.run(["perf","report","--stdio","--no-inline","--no-children","--sort","symbol","--show-nr-samples","--percent-limit","0.4","-g","none","-i",str(r/(w+".perf"))],stdout=f,check=True)
