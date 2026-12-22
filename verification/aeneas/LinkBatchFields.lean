import LinkBatchShared
import LinkSlotContext
import LinkBatchSizes

/-! Read the eager value and the definition seen by the size query
from the same destination in global ID order. Unresolved unused slots
retain the normalized null target. -/
open Aeneas Aeneas.Std Result Relr.Extracted.Reader Relr.Elf Relr.Elf.Objects
open LinkObjects LinkLayout LinkPlan
open bald_resolve_binding.bald_resolve_types
namespace LinkReference.Batch
set_option maxRecDepth 16384
set_option maxHeartbeats 4500000

variable {ss : List Keys.Shard} {qs : List Keys.Label} {idx : Nat} {f : FileInfo}
    {select : SelectorFn} {j : Job} {l : Layout} {g : Global}
    {s : Symbols} {meaning : Interpretation} {id : Std.U32}

def Fields (s : Symbols) (id m : Std.U32) (d : Destination) :=
  (∀ b : Slots.Base, ∃ v, Slots.Live (Slots.context b s) id v d.address ∧
    v.def = if d.weak_undefined then .WeakUndef else .Section ⟨0#u32,m⟩) ∧
  (∀ x : Direct.ApplyInput, ∃ z, (s.configure x).resolution.globals.val[id.val]? = some z ∧
    z.def = (if d.weak_undefined then .WeakUndef else .Section ⟨0#u32,m⟩) ∧
    ∃ file, (s.configure x).layout.files.val[0]? = some file ∧
      Dispatch.Sizes.Entry file ⟨0#u32,m⟩ d.size)

theorem Reads.fields (read : Reads ss qs idx f select j l g s)
    (names : Interprets meaning qs idx f (Equivalent select j l)) (mem : id ∈ s.row.val) :
    ∃ o m, (destinations ss meaning select j l g)[id.val]? = some o ∧
      s.owners.val[id.val]? = some m ∧ Fields s id m (o.getD Binding.nullTarget) := by
  obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨q,m,slot,lookup,owner,found⟩ := read i id hit
  refine ⟨decision select j l g (meaning q),m,?_,owner,?_⟩
  · simp [destinations,lookup]
  · rw [names i q slot g]
    exact ⟨fun b => Slots.owner_value b owner found,fun x => Symbols.owner_size x owner found⟩

end LinkReference.Batch
