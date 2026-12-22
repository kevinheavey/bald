import LinkEagerSelect
import LinkEagerContext

/-! Compute addresses from the actual resolved globals, in global
ID order. A successful binding pass already includes the duplicate
check and the conversion of the selected definition. -/
open Aeneas Aeneas.Std Result LinkObjects LinkLayout LinkPlan LinkResolve
open LinkReference.Batch LinkReference.Defining
namespace LinkReference.Eager
set_option maxRecDepth 16384
set_option maxHeartbeats 3900000

def byGlobal (mode : GlobalValue.Mode) (r : Request) (j : Job) (l : Layout)
    (word : Binding.Bytes) (g : InputGlobal) : Option Destination :=
  match (deliver mode r j l (key (spellingOf word)) (nameQuery r j word).2 g.def).match with
  | .ok (.resolved t) => some t
  | _ => none

private theorem produced {α β : Type} {x : Result α} {f : α → Result β} {z : β}
    (run : Aeneas.Std.bind x f = ok z) : ∃ y, x = ok y ∧ f y = ok z := by
  cases x with
  | ret y => exact ⟨y,rfl,by simpa only [bind_ok] using run⟩
  | vis => simp at run
  | div => simp at run

variable {r : Request} {j : Job} {l : Layout} {strict : Bool} {addr : NameAddress}
    {word : Binding.Bytes} {g : InputGlobal} {ps : List NamePart}
    {total : Std.U32} {gs : Slice InputGlobal}

theorem from_global (mode : GlobalValue.Mode) (l : Layout)
    (run : bySpelling strict r j addr word = ok g) (small : word.val.length < 2^32) :
    byGlobal mode r j l word g =
      decision (selector strict mode r) j l (initialInput addr word) (nameQuery r j word) := by
  rw [bySpelling,GlobalValue.undefined_global small,bind_ok,(GlobalValue.initialized_name small).2.1,
    bind_ok,initial_fields,bind_ok] at run
  obtain ⟨cur,call,finish⟩ := produced run
  split at finish
  · simp at finish
  rename_i no
  obtain ⟨v,cast,done⟩ := produced finish
  cases Result.ok_injective done
  have seed : initial (initialInput addr word) = initialInput addr word := rfl
  simp only [decision,nameQuery,selector,seed,call,bind_ok,ite_eq_right no,cast]
  rfl

theorem by_globals (mode : GlobalValue.Mode) (l : Layout)
    (res : Resolved strict r j addr ps total gs) :
    (joinedNames ps).zipWith (byGlobal mode r j l) gs.val =
      nameTargets ps (selector strict mode r) r j l addr := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_zipWith,nameTargets,List.getElem?_map]
  cases hit : (joinedNames ps)[i]? with
  | none => rfl
  | some word =>
    obtain ⟨g,slot,run,chosen⟩ := res.slot i word hit
    have small : word.val.length < 2^32 := chosen.length ▸ g.name.len.bv.isLt
    rw [slot]
    exact congrArg some (from_global mode l run small)

end LinkReference.Eager
