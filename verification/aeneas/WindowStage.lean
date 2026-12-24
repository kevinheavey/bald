import BaldJoinLayout

/-! The last field of `Addressed`: the program lies in one window near its base (`Compact`). Its size follows from those of the
output sections, so what is left is that Bald's tables and padding stay below what `room` allows (`Sparing`). -/
open Aeneas Aeneas.Std Result
open LinkObjects LinkPlan LinkReference
namespace WindowStage
open BaldStage
variable {d : Demand} {m : Match} {σ : Type} [bald_output_apply_types.Foreign σ] {b : Binding σ} {s : Sections} {sizes : List Nat} {t : Target} {g : Plan} {a : Addresses}

/-- Everything that the program loads lies between `base` and `top`. -/
structure Window (a : Addresses) (g : Plan) (ps : List Part) (base top : Nat) : Prop where
  sections : ∀ p ∈ ps, ∀ o, a.outputs[(g.place p.block.id).1]? = some o → base ≤ o.addr.val ∧ o.addr.val + o.size.val ≤ top
  loads : ∀ h ∈ a.loads, base ≤ h.segment.vaddr ∧ h.segment.vaddr + h.segment.memsz ≤ top
  block : ∀ h ∈ a.block, base ≤ h.vaddr ∧ Relr.Dynamic.TlsLayout.Mir.threadPointer h ≤ top

theorem whole_parts (g : Plan) (t : Target) (block : Tls.Audit.Template) {p : Part} (mem : p ∈ (g.whole t block).parts) : p ∈ g.parts t := by
  unfold Plan.whole at mem
  unfold Plan.parts
  split at mem
  · exact List.mem_append_left _ mem
  · exact mem

/-- **The field `compact`.** -/
theorem compact (arranged : Arranged d sizes s m b t g) (merged : Merged s m b t g)
    (same : a.outputs.length = s.outputs.length ∧ ∀ (k : Nat) o o', s.outputs[k]? = some o → a.outputs[k]? = some o' →
      o'.flags = o.flags ∧ o'.sh_type = o.sh_type ∧ o.size.val ≤ o'.size.val ∧ max 1 o.align.val ∣ max 1 o'.align.val)
    {base top : Nat} (window : Window a g (g.parts t) base top) (near : base ≤ 2^22)
    (sparing : top ≤ base + Equivalence.room (g.whole t a.block)) :
    Equivalence.Compact (g.whole t a.block) (g.layout a t) a.loads a.block := by
  refine ⟨base,near,fun p mem => ?_,fun h mem _ => ?_,fun h mem => ?_⟩
  · have mem := whole_parts g t a.block mem
    obtain ⟨⟨o,here,inside,-⟩⟩ := fits arranged merged mem
    have lt : (g.place p.block.id).1 < a.outputs.length := by rw [same.1]; exact (List.getElem?_eq_some_iff.mp here).1
    have here' := List.getElem?_eq_getElem lt
    have size := (same.2 _ _ _ here here').2.2.1
    obtain ⟨lo,hi⟩ := window.sections p mem _ here'
    rw [at_part merged mem]
    unfold Plan.base
    rw [here']
    dsimp only
    omega
  · have := window.loads h mem; omega
  · have := window.block h mem; omega

#print axioms compact
end WindowStage
