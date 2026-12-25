import DynamicRows

/-! The writer asks for a symbol by its position in the list that layout made. It gets the symbol there, and the row made from the name at
the same position. -/
open Aeneas Aeneas.Std Result
open PartialLoop (Gives)
open bald_output_dyn_entry
open bald_input_types (GlobalId)
open bald_layout_types (DynStringOffset)
namespace ListedSymbols

variable {σ : Type} [Foreign σ] [Calls σ]

/-- What `Records::at` returns. -/
theorem listed (r : Records (σ := σ)) (position : Std.Usize) : Gives (Records.at r position) fun out => ∀ s, out = .Ok s →
    ∃ g place, r.dynamic.dynsyms.val[position.val]? = some g ∧ r.dynamic.dynsym_name_offs.val[position.val]? = some place ∧
      Records.entry r g place = ok (.Ok s) := by
  unfold Records.at
  simp only [alloc.rcs.arc.Arc.Insts.CoreOpsDerefDeref.deref,bind_ok]
  exact Gives.step fun g one => Gives.step fun place two made ran s is => ⟨g,place,PartialLoop.got g one,PartialLoop.got place two,by rw [ran,is]⟩

/-- An error ends the function. -/
local macro "fails" e:ident : tactic => `(tactic| (
  intro out back s eq
  subst eq
  rcases $e:ident with ⟨⟨⟩⟩ | _
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] at back))

/-- The row names the text at this place. -/
theorem own_name (r : Records (σ := σ)) (g : GlobalId) (place : DynStringOffset) : Gives (Records.entry r g place) fun out => ∀ s, out = .Ok s → s.st_name = place := by
  unfold Records.entry
  refine Gives.step fun _ _ => Gives.step fun _ _ => Gives.step fun cf _ => ?_
  cases cf with
  | Break e => fails e
  | Continue _ =>
    refine Gives.step fun _ _ => Gives.step fun _ _ => Gives.step fun _ _ => Gives.step fun cf _ => ?_
    cases cf with
    | Break e => fails e
    | Continue x =>
      refine Gives.step fun _ _ => Gives.step fun cf _ => ?_
      cases cf with
      | Break e => fails e
      | Continue v =>
        refine Gives.step fun _ _ => Gives.step fun i got => Gives.step fun _ _ => Gives.ret fun s eq => ?_
        cases eq
        simpa [bald_layout_types.DynStringOffset.get] using got.symm

#print axioms listed
#print axioms own_name
end ListedSymbols
