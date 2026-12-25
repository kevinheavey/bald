"""Audited theorems that end a chain and that no closed theorem applies: ends.py TREE FOLDER…"""
import re,sys
from pathlib import Path
from collections import defaultdict,Counter
tree=Path(sys.argv[1]); audited=defaultdict(set)
for p in (tree/"verification").rglob("*.lean"):
    ns=[]
    for l in p.read_text().splitlines():
        if m:=re.match(r"#print axioms (\S+)",l): audited[p.stem].add(m[1])
kind={}; direct={}; why={}; result={}; uses=defaultdict(set); entry=defaultdict(set)
for folder in sys.argv[2:]:
    for t in Path(folder).glob("*.tsv"):
        for l in t.read_text().splitlines():
            n,f,k,u,w,r,*d=l.split("\t"); key=f"{f}:{n}"; kind[key]=k; why[key]=w.split(); direct[key]=set(d[0].split()) if d else set(u.split()); result[key]=r; uses[key]|=set(u.split()); entry[key].add(t.stem)
reached=set(); todo=[k for k,v in kind.items() if v in("closed","inner")]
while todo:
    k=todo.pop()
    if k in reached: continue
    reached.add(k); todo+=[u for u in direct.get(k,()) if u not in reached]
# A definition's value may carry proofs under its own assumptions: count only through theorems and closed uses.
usedby=defaultdict(set)
for k,us in uses.items():
    for u in us: usedby[u].add(k)
def isaud(k):
    f,n=k.split(":",1); return any(n==a or n.endswith("."+a) for a in audited.get(f,()))
last={(f,a.split('.')[-1]) for f,s in audited.items() for a in s}; aud=[k for k in kind if (k.split(':',1)[0],k.split('.')[-1].split(':')[-1]) in last and isaud(k)]; audset=set(aud)
openaud=[k for k in aud if kind[k]=="open"]
un=[k for k in openaud if k not in reached]
def users(k):
    # Theorems above it, also through internal parts and definitions.
    seen=set(); todo=[*usedby[k]]; out=set()
    while todo:
        x=todo.pop()
        if x in seen: continue
        seen.add(x)
        if kind[x]!="def" and x!=k: out.add(x)
        todo+=usedby[x]
    return out
# Whatever an audited theorem rests on, at any distance, is no end.
below=set(); todo=[u for k in aud for u in uses[k]]
while todo:
    x=todo.pop()
    if x in below: continue
    below.add(x); todo+=uses[x]
ends=[k for k in un if k not in below]
print("entries",len({e for v in entry.values() for e in v}),"audited",len(aud),"closed",len(aud)-len(openaud),"open",len(openaud),"without example",len(un),"ends of these",len(ends))
missing=[] and [f"{f}:{a}" for f,s in audited.items() for a in s if any(k.startswith(f+":") for k in kind) and not any(k.startswith(f+":") and (k.endswith(":"+a) or k.endswith("."+a)) for k in kind)]
print("audited names not in graph",len(missing),missing[:8])

isA=lambda k: bool(why[k])
A=[k for k in ends if isA(k)]; only=[k for k in A if set(why[k])<={"shared"}]
print("ends in A",len(A),"of these only `shared`",len(only),"ends in B",len(ends)-len(A))
partial=[k for k in aud if kind[k]=="closed" and result[k].split(".")[-1] in("Every","Gives","Passed")]
print("closed audited theorems that prove a partial predicate",len(partial))
where={p.stem:p.relative_to(tree).as_posix() for p in (tree/"verification").rglob("*.lean")}
owner={}; date=stream=file=""; first=None
for l in Path(__file__).with_name("runs").joinpath("added.txt").read_text(errors="replace").splitlines():
    if l.startswith("@@@"): _,date,*s=l.split(" "); stream=s[0] if s and s[0] else "?"; first=first or l
    elif l.startswith("+++ "): file=Path(l[4:]).stem
    # The history starts with one commit that has everything before it.
    else: owner.setdefault((file,l.split()[2].split(".")[-1]),(stream,date))
def own(k):
    f,n=k.split(":",1); return " ".join(owner.get((f,n.split(".")[-1]),("?","before")))
for title,group in (("A",[k for k in A if k not in only]),("A, only two hypotheses about one value",only)):
    print("\n##",title,len(group))
    for k in sorted(group,key=lambda k:(own(k),sorted(entry[k]),k)): print("\t".join([own(k),",".join(sorted(entry[k])),k,where[k.split(":")[0]]," ".join(why[k])]))
if "--named" in sys.argv: pass
docs="".join((tree/"clanker-docs"/n).read_text() for n in ("claim-stages.md","link-claim.md")); words=set(re.findall(r"[\w.'₂]+",docs))

# Which predicates some theorem without hypotheses proves: as its conclusion, or by building the structure.
shown={}
for k in sorted(reached):
    if kind.get(k)=="closed" and result[k]: shown.setdefault(result[k],k)
for want in ("closed","def","open"):
    for k in sorted(reached):
        if kind.get(k)==want:
            for u in uses[k]:
                n=u.split(":",1)[-1]
                if n.endswith(".mk"): shown.setdefault(n[:-3],k)
def example(k):
    ps=[w.split(":",1)[1] for w in why[k] if w.startswith(("own:","data:"))]
    if not ps: return ""
    if all(p in shown for p in ps): return "all: "+" ".join(sorted({shown[p] for p in ps})[:3])
    return "missing: "+" ".join(p.split(".")[-1] for p in ps if p not in shown)
runs=Path(__file__).with_name("runs")
(runs/"example.tsv").write_text("".join(f"{k}\t{example(k)}\n" for k in un))
(runs/"partial.tsv").write_text("".join(f"{own(k).split()[0]}\t{','.join(sorted(entry[k]))}\t{k}\t{result[k]}\n" for k in sorted(partial)))
print("\n@@ named in the documents, without example, but used")
for k in sorted(un):
    f,n=k.split(":",1)
    if k not in ends and f in words and n.split(".")[-1] in words: print("N\t"+own(k)+"\t"+",".join(sorted(entry[k]))+"\t"+k+"\t"+" ".join(why[k]))
