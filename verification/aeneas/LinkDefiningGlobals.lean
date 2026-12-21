import LinkDefiningSize

/-! Resolve the whole array of borrowed names. One result per
global ID is shared by all selected files and all SIZE sites. -/
open Aeneas Aeneas.Std Result LinkObjects LinkResolve
open LinkReference.Batch Direct.bald_resolve_types
namespace LinkReference.Defining
set_option maxHeartbeats 3300000
set_option maxRecDepth 8192

def asSlice {α : Type} (xs : List α) : Result (Slice α) :=
  if h : xs.length ≤ Std.Usize.max then ok (.from xs h) else fail .integerOverflow

def globals (lld : Bool) (r : Request) (j : Job) (addr : NameAddress) (ps : List NamePart) :
    Result (Slice Global) := do
  let names ← readNames ps
  let gs ← names.mapM (bySpelling lld r j addr)
  asSlice gs

structure Resolved (lld : Bool) (r : Request) (j : Job) (addr : NameAddress) (ps : List NamePart)
    (total : Std.U32) (gs : Slice Global) : Prop where
  run : globals lld r j addr ps = ok gs
  count : gs.val.length = total.val
  slot : ∀ (i : Nat) word, (joinedNames ps)[i]? = some word →
    ∃ g, gs.val[i]? = some g ∧ bySpelling lld r j addr word = ok g ∧ Chosen r j addr word g

theorem fits_host {n : Nat} (small : n < 2^32) : n ≤ Std.Usize.max := by
  rw [Usize.max,Usize.numBits,UScalarTy.Usize_numBits_eq]
  rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega

variable {d : NameData} {n : Std.Usize} {r : Request} {j : Job} {flags : InputRow → Std.U32}
    {ss : List Keys.Shard} {total : Std.U32} {bs : Keys.Bases} {t : Keys.Table}
    {fs : List PackedFile} {ps : List NamePart} {lld : Bool}

theorem resolved (ready : prepare r = .ok j) (sound : Sound j.source.input) (host : Binding.InMemory r)
    (parts : NameParts d n r j flags fs ss bs t ps) (dir : Batch.Directory ss d n r j total bs t)
    (addr : NameAddress) (plain : lld → ∀ k, OrdinaryName j k) :
    ∃ gs, Resolved lld r j addr ps total gs := by
  have valid (word) (mem : word ∈ joinedNames ps) :
      ∃ g, bySpelling lld r j addr word = ok g ∧ Chosen r j addr word g := by
    have present := List.mem_dedup.mp ((parts.exact_names dir).mem_iff.mp (List.mem_map_of_mem mem))
    have small : word.val.length < 2^32 := by simpa [spellingOf] using dir.faith.length present
    exact chosen ready sound host addr small (fun strict => plain strict _)
  obtain ⟨gs,run,len,get⟩ := map_slots (xs := joinedNames ps) (g := bySpelling lld r j addr)
    (fun word mem => (valid word mem).imp fun _ h => h.1)
  have count := len.trans (parts.read dir).2
  have room := count.le.trans (fits_host total.bv.isLt)
  refine ⟨.from gs room,?_,by rw [Slice.from_val,count],?_⟩
  · rw [globals,(parts.read dir).1,bind_ok,run,bind_ok,asSlice,dite_eq_left room]
  intro i word hit
  obtain ⟨g,call,view⟩ := valid word (List.mem_of_getElem? hit)
  exact ⟨g,by rw [Slice.from_val]; exact get i word g hit call,call,view⟩

end LinkReference.Defining
