S="/tmp/claude-0/s/298421689966/scratchpad/"
from collections import Counter
ex=dict(l.rstrip("\n").split("\t") for l in open(S+"runs/example.tsv"))
rows=[l.rstrip("\n").split("\t") for l in open(S+"runs/hand-elf.tsv")]
out=["priority\tstream\tentry\tmodule\ttheorem\thypotheses\texample"]; c=Counter()
def table(r):
    e=ex[f"{r[4]}:{r[5]}"]; w=r[6].split()
    if e.startswith("all"):
        # Predicates that each hold somewhere, and nothing but plain hypotheses beside them.
        e=("apply: " if not {"quantifier","equation","other"}&set(w) and not any(x.startswith("library:") for x in w) else "partly: ")+e[5:]
    elif not e: e="none"
    p={"2":1,"1":2,"0":3}[r[1]] if r[2]=="True" or r[1]!="0" else 4
    o=r[0] if r[0]!="?" else "85" if r[3]=="eh-frame-read" else "130"
    c[(p,e.split(":")[0])]+=1
    return "\t".join([str(p),o,r[3],r[4],r[5].split(".")[-1],r[6],e])
out+=[table(r) for r in rows]
open(S+"runs/unshown-elf.tsv","w").write("\n".join(sorted(out[1:],key=lambda l:(l[0],int(l.split("\t")[1]),l)) and [out[0]]+sorted(out[1:],key=lambda l:(l[0],int(l.split("\t")[1]),l)))+"\n")
for k in sorted(c): print(k,c[k])
print(Counter(l.split("\t")[1] for l in out[1:]).most_common(4))
