import re,sys
from pathlib import Path
from collections import defaultdict,Counter
S=Path("/tmp/claude-0/s/298421689966/scratchpad")
docs="".join(Path("clanker-docs",n).read_text() for n in ("claim-stages.md","link-claim.md"))
words=set(re.findall(r"[\w.']+",docs)); 
near=defaultdict(Counter); stream=file=""
for l in (S/"runs/added.txt").read_text(errors="replace").splitlines():
    if l.startswith("@@@"): s=l.split(" ")[2:]; stream=s[0] if s and s[0] else ""
    elif l.startswith("+++ "): file=Path(l[4:]).stem
    elif stream: near[file][stream]+=1
rows=[]
for l in (S/f"runs/ends-{sys.argv[1]}.txt").read_text().splitlines():
    p=l.split("\t")
    if p[0]=="N": p=p[1:]
    if len(p)<4 or ":" not in p[2]: continue
    if len(p)==4: p=[p[0],p[1],p[2],"",p[3]]
    o=p[0].split()[0]; f,n=p[2].split(":",1); w=p[4].split()
    if o=="?" and near[f]: o=near[f].most_common(1)[0][0]
    strong=any(x.split(":")[0] in("own","data","quantifier") for x in w)
    short=n.split(".")[-1]
    # The document names the theorem itself, or the module that holds it.
    claim=2 if (short in words and f in words) or n in words else 1 if f in words else 0
    rows.append((o,claim,strong,p[1],f,n,p[4]))
print(len(rows),"claim named",sum(r[1]==2 for r in rows),"module named",sum(r[1]==1 for r in rows),"strong",sum(r[2] for r in rows),"unowned",sum(r[0]=="?" for r in rows))
with (S/f"runs/hand-{sys.argv[1]}.tsv").open("w") as out:
    for r in sorted(rows,key=lambda r:(-r[1],not r[2],r[0],r[3],r[4],r[5])): print(*r,sep="\t",file=out)
c=defaultdict(Counter)
for r in rows: c[r[0]][("claim" if r[1]==2 else "module" if r[1] else "rest")+("" if r[2] else "-weak")]+=1
for o in sorted(c,key=lambda o:-sum(c[o].values())): print(o,sum(c[o].values()),dict(c[o]))
