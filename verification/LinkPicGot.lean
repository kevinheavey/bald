import LinkPicIndex

/-! Reserve the static x86-64 GOT as one more part and place it with the
ordinary sections. -/
namespace LinkReference.Pic
open LinkLayout LinkPlan LinkObjects LinkResolve Relr.Elf

/-- Include the original blocks as well as live parts. Compaction can
remove a frame section entirely. A stale reference to its ID must not
start pointing to a newly allocated GOT or dynamic table. -/
def freshId (j : Job) :=
  let last := j.source.blocks.foldl (fun n b => max n b.id) 0
  LinkIndex.after (((j.parts.map (·.block.id)) ++ j.absoluteIds).foldl max last)

def synthetic (j : Job) (id : Nat) (name : String) (size flags align : Nat) : Part :=
  ⟨⟨j.options.command,id,[],false,false,[],none⟩,size,flags,false,LinkReserved.ascii name,align,[],0,[],false,none⟩

def withGot (j : Job) (relax : Bool) : Job :=
  let keys := gotKeys j relax
  let count := keys.length + (anchor j keys).length
  if count == 0 then j else
    let got := synthetic j (freshId j) ".got" (8*count) 3 8
    let label : Objects.Symbol := ⟨LinkReserved.ascii "_GLOBAL_OFFSET_TABLE_",0,1,0,0,0⟩
    { j with parts := { got with labels := [label] } :: j.parts }

def staticPlan (j : Job) (relax : Bool) : ResultOf Plan := do
  let out := withGot j relax
  need (decide (Supported out) && covered j.source (layout out)) "invalid GOT placement"
  let l := layout out
  return ⟨directory out,fields j l (atId l (freshId j)) relax,target l j.start⟩

end LinkReference.Pic
