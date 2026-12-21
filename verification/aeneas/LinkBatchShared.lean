import LinkBatchOwners

/-! Different referring files can choose different representatives.
For a common interpretation of names, reading either representative
projects the same destination from one table in global ID order. -/
open Aeneas Aeneas.Std Result Relr.Extracted.Reader Relr.Elf Relr.Elf.Objects
open LinkObjects LinkLayout LinkPlan
open bald_resolve_binding.bald_resolve_types
namespace LinkReference.Batch
set_option maxHeartbeats 3000000

abbrev Interpretation := Keys.Label → Query

def Interprets (meaning : Interpretation) (qs : List Keys.Label) (idx : Nat) (f : FileInfo)
    (same : Query → Query → Prop) :=
  ∀ (i : Nat) q, qs[i]? = some q → same (meaning q) (symbolAt idx f (firstNonlocal f + i))

def destinations (ss : List Keys.Shard) (meaning : Interpretation)
    (select : SelectorFn) (j : Job) (l : Layout) (g : Global) :=
  (Keys.sequence 0 ss).map (fun q => decision select j l g (meaning q))

def Symbols.observations {α : Type} (s : Symbols) (observe : Option Destination → α) :=
  s.byGlobal (fun m => observe s.rows[m.val]?.join)

variable {ss : List Keys.Shard} {qs qs' : List Keys.Label} {idx idx' : Nat}
    {f f' : FileInfo} {select : SelectorFn} {j : Job} {l : Layout} {g : Global}
    {s s' : Symbols} {meaning : Interpretation} {id : Std.U32}

theorem destinations_length (ss : List Keys.Shard) (meaning : Interpretation)
    (select : SelectorFn) (j : Job) (l : Layout) (g : Global) :
    (destinations ss meaning select j l g).length = Keys.capacity ss := by
  rw [destinations,List.length_map,Keys.sequence_length]

theorem Reads.projects (read : Reads ss qs idx f select j l g s)
    (names : Interprets meaning qs idx f (Equivalent select j l)) (mem : id ∈ s.row.val) {α : Type}
    (observe : Option Destination → α) :
    (s.observations observe).val[id.val]? =
      ((destinations ss meaning select j l g).map observe)[id.val]? := by
  obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨q,m,slot,lookup,owner,found⟩ := read i id hit
  simp [Symbols.observations,Symbols.byGlobal,owner,found,destinations,lookup,names i q slot g]

theorem Reads.shared (left : Reads ss qs idx f select j l g s)
    (right : Reads ss qs' idx' f' select j l g s')
    (names : Interprets meaning qs idx f (Equivalent select j l))
    (other : Interprets meaning qs' idx' f' (Equivalent select j l))
    (a : id ∈ s.row.val) (b : id ∈ s'.row.val) {α : Type} (observe : Option Destination → α) :
    (s.observations observe).val[id.val]? = (s'.observations observe).val[id.val]? :=
  (left.projects names a observe).trans (right.projects other b observe).symm

end LinkReference.Batch
