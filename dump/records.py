import os, sys, random, subprocess, shutil
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
sys.path.insert(0, str(Path(__file__).parent.parent/"verification"))
import pe_link_claim as c
S = Path(os.environ["DUMP_DIR"]); BALD = Path(os.environ["DUMP_BALD"])
root = S/"links"; shutil.rmtree(root, ignore_errors=True); root.mkdir()
def one(seed):
    rnd = random.Random(seed); work = root/str(seed); work.mkdir()
    machine = rnd.choice(("x64","x64","x86","arm64")); called = rnd.choice(("lld-link","lld-link","link","ld.lld","ld"))
    gnu = called.startswith("ld")and called!="lld-link"
    gnu = called.startswith("ld")
    if called=="ld" and machine=="arm64": called="ld.lld"
    args = c.command(work, rnd, machine, gnu, called=="ld")
    if machine=="x86" and not gnu and "/safeseh:no" not in args: args.append("/safeseh:no")
    p = work/called; p.symlink_to(BALD)
    full=[*args,*(["-o","out"] if gnu else ["/out:out"])]
    env={**os.environ,"BALD_CACHE":"0","BALD_INCREMENTAL":"0","BALD_DUMP":str(work/"dump")}
    r=subprocess.run([p,*full],cwd=work,env=env,capture_output=True,text=True)
    if r.returncode or not (work/"dump").exists(): shutil.rmtree(work); return "refused"
    r=subprocess.run([Path(os.environ["LEAN_PATH"])/"PeLinkPlacedReplay","dump","out",called,*full],cwd=work,capture_output=True,text=True)
    if r.returncode==0: shutil.rmtree(work); return "fits "+r.stdout.split(":")[1].strip()
    return f"BAD {seed} {called} {machine}: {r.stdout.strip()} {chr(10).join(l for l in r.stderr.splitlines() if l.startswith("  "))}"
a,b=int(sys.argv[1]),int(sys.argv[2])
with ThreadPoolExecutor(4) as pool: out=list(pool.map(one,range(b,b+a)))
print(sum(o.startswith("fits") for o in out),"fit",out.count("refused"),"refused")
for o in [o for o in out if o.startswith("BAD")][:int(os.environ.get("N","8"))]: print(o)
print([o for o in out if o.startswith("fits")][:3])
import re,collections
tot=collections.Counter()
for o in out:
    for n,k in re.findall(r"(\d+) (spots|parts|folded|commons|pointers|tables|neighbors)",o):
        tot[k]+=int(n); tot[k+" links"]+=int(n)>0
print(dict(tot))
