import WasmParseTargets
import WasmParseFrames

/-! Which of the custom sections that Bald keeps each section of the file is. -/
open Aeneas Aeneas.Std Result bald_wasm_parse
namespace WasmParse

/-- `found` has the place of each of the first `n` custom sections under its section number, and nothing else. -/
structure CustomsAt (customs : List CustomPart) (sections : Nat) (n : Nat) (found : List (Option Std.Usize)) : Prop where
  length : found.length = sections
  has : ∀ (i : Nat) (c : CustomPart), i < n → customs[i]? = some c → ∃ k : Std.Usize, k.val = i ∧ found[c.section.val]? = some (some k)
  none_else : ∀ (t : Nat) (k : Std.Usize), found[t]? = some (some k) → k.val < n ∧ ∃ c, customs[k.val]? = some c ∧ c.section.val = t

theorem customs_placed (customs : Slice CustomPart) (sections : Std.Usize) (inside : ∀ c ∈ customs.val, c.section.val < sections.val)
    (apart : customs.val.Pairwise fun a b => a.section.val ≠ b.section.val) :
    ∃ v, bald_wasm_input_relocs.input_relocs.customs_by_section customs sections = ok v ∧ CustomsAt customs.val sections.val customs.val.length v.val := by
  unfold bald_wasm_input_relocs.input_relocs.customs_by_section
  obtain ⟨v,fill,vv,-⟩ := Straight.result (alloc.vec.from_elem_global_spec (core.clone.CloneOption core.clone.CloneUsize) none sections rfl)
  suffices all : ∀ n i (c : Std.Usize) (v : alloc.vec.Vec (Option Std.Usize)), i + n = customs.val.length → c.val = i → CustomsAt customs.val sections.val i v.val →
      ∃ v', bald_wasm_input_relocs.input_relocs.customs_by_section_loop ⟨⟨customs,i⟩,c⟩ v = ok v' ∧ CustomsAt customs.val sections.val customs.val.length v'.val by
    obtain ⟨v',run,h⟩ := all customs.val.length 0 0#usize v (by omega) rfl ⟨by rw [vv]; simp,by omega,fun t k h => by
      rw [vv,List.getElem?_replicate] at h; split at h <;> simp at h⟩
    exact ⟨v',(Straight.pass fill _).trans ((Straight.pass rfl _).trans ((Straight.pass rfl _).trans run)),h⟩
  intro n
  induction n with
  | zero =>
    intro i c v left at_ h
    unfold bald_wasm_input_relocs.input_relocs.customs_by_section_loop
    rw [loop.eq_def]
    exact ⟨v,Straight.pass (x := ControlFlow.done v) (Straight.pass (enumerate_end customs i c (by omega)) _) _,by rw [show customs.val.length = i by omega]; exact h⟩
  | succ n ih =>
    intro i c v left at_ h
    have lt : i < customs.val.length := by omega
    obtain ⟨c',at',next⟩ := enumerate_next customs i c at_ lt
    have there : customs.val[i]? = some customs.val[i] := List.getElem?_eq_getElem lt
    have low : customs.val[i].section.val < v.val.length := by rw [h.length]; exact inside _ (List.getElem_mem lt)
    obtain ⟨back,borrow,is⟩ := index_mut_vec v customs.val[i].section _ (List.getElem?_eq_getElem low)
    obtain ⟨v',run,h'⟩ := ih (i+1) c' (back (some c)) (by omega) at' (by
      have other (j : Nat) (d : CustomPart) (e : customs.val[j]? = some d) (ne : j ≠ i) : customs.val[i].section.val ≠ d.section.val := by
        obtain ⟨jl,rfl⟩ := List.getElem?_eq_some_iff.mp e
        rcases Nat.lt_or_gt_of_ne ne with less | more
        · exact (List.pairwise_iff_getElem.mp apart j i jl lt less).symm
        · exact List.pairwise_iff_getElem.mp apart i j lt jl more
      refine ⟨by rw [is]; simpa using h.length,fun j d less e => ?_,fun t k e => ?_⟩
      · by_cases same : j = i
        · subst same
          rw [there] at e; cases e
          exact ⟨c,at_,by rw [is,List.getElem?_set_self low]⟩
        · rw [is,List.getElem?_set_ne (other j d e same)]
          exact h.has j d (by omega) e
      · rw [is] at e
        by_cases same : customs.val[i].section.val = t
        · subst same
          rw [List.getElem?_set_self low] at e
          cases e
          exact ⟨by omega,_,by rw [at_]; exact there,rfl⟩
        · rw [List.getElem?_set_ne same] at e
          obtain ⟨a,b⟩ := h.none_else t k e
          exact ⟨by omega,b⟩)
    refine ⟨v',?_,h'⟩
    unfold bald_wasm_input_relocs.input_relocs.customs_by_section_loop at run ⊢
    rw [loop.eq_def]
    refine (Straight.pass (x := ControlFlow.cont (⟨⟨customs,i+1⟩,c'⟩,back (some c))) ?_ _).trans run
    exact (Straight.pass next _).trans ((Straight.pass borrow _).trans rfl)

#print axioms customs_placed
end WasmParse
