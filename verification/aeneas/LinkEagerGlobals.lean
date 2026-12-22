import LinkEagerDefinition
import LinkDefiningGlobals

/-! Project the complete array of selected globals once, in the
same order used by the SIZE translation. The profile excludes
dynamic and deferred entries instead of synthesizing replacements. -/
open Aeneas Aeneas.Std Result LinkObjects LinkResolve
open LinkReference.Defining LinkReference.Batch
open _root_.Slots.bald_resolve_types
namespace LinkReference.Eager
set_option maxRecDepth 16384
set_option maxHeartbeats 3800000

def bindings (src : Slice InputGlobal) : Result (Slice Global) := do
  let gs ← src.val.mapM copyGlobal
  asSlice gs

structure Bindings (fs : Slice InputFile) (src : Slice InputGlobal) (gs : Slice Global) : Prop where
  run : bindings src = ok gs
  length : gs.val.length = src.val.length
  slot : ∀ (i : Nat) g, src.val[i]? = some g → ∃ x, gs.val[i]? = some x ∧ Copied fs g x

variable {r : Request} {j : Job} {fs : Slice InputFile} {base : InputFile}
    {lld : Bool} {addr : NameAddress} {ps : List NamePart}
    {total : Std.U32} {src : Slice InputGlobal}

theorem mapped (ready : prepare r = .ok j) (host : Binding.InMemory r) (direct : Binding.Direct r)
    (fits : FitsFiles j)
    (files : Loaded base r j fs) (resolved : Resolved lld r j addr ps total src)
    (len : (joinedNames ps).length = total.val) :
    ∃ gs, Bindings fs src gs := by
  have valid (g) (mem : g ∈ src.val) : ∃ x, Copied fs g x := by
    obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp mem
    have inside : i < (joinedNames ps).length := by
      rw [len,← resolved.count]; exact (List.getElem?_eq_some_iff.mp hit).choose
    obtain ⟨v,atGlobal,_,chosen⟩ := resolved.slot i _ (List.getElem?_eq_getElem inside)
    cases Option.some.inj (atGlobal.symm.trans hit)
    obtain ⟨d,run,usable⟩ := winner chosen.winner rfl ready host direct fits files
    exact copied run usable
  obtain ⟨gs,run,count,slot⟩ := map_slots (xs := src.val) (g := copyGlobal)
    (fun g mem => (valid g mem).imp fun _ h => h.result)
  have bound := count.le.trans src.property
  refine ⟨.from gs bound,?_,by rw [Slice.from_val,count],?_⟩
  · rw [bindings,run,bind_ok,asSlice,dite_eq_left bound]
  intro i g hit
  obtain ⟨x,copy⟩ := valid _ (List.mem_of_getElem? hit)
  exact ⟨x,by rw [Slice.from_val]; exact slot i g x hit copy.result,copy⟩

end LinkReference.Eager
