import LoadStage
import NameTests

/-! Which section the default layout pads as GNU ld does: the first `.bss` with memory. -/
open Aeneas Aeneas.Std Result bald_layout_builtin_step
open Relr.Dynamic.Merge NameTests
namespace PaddedBss
open LoadStage
-- The two builds of the crate count in different ways, so each needs other steps.
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- A `.bss` with memory. -/
def Bss (s : Step.Section) : Prop := bytes s.name = str ".bss" ∧ s.size.val ≠ 0

theorem is_bss (n : Slice Std.U8) : Among [str ".bss"] n (plain.is_bss n) := by
  rw [show str ".bss" = [46,98,115,115] by decide]
  unfold plain.is_bss
  among

/-- The first `.bss` with memory. -/
def First (outs : Slice Step.Section) (r : Option Std.Usize) : Prop :=
  (∀ i, r = some i → ∃ s, outs.val[i.val]? = some s ∧ Bss s ∧ ∀ (j : Nat) t, j < i.val → outs.val[j]? = some t → ¬Bss t) ∧
    (r = none → ∀ s ∈ outs.val, ¬Bss s)

theorem searched (outs : Slice Step.Section) :
    ∃ o, plain.padded_bss_loop outs 0#usize = ok o ∧ First outs (o.getD none) := by
  have short := outs.property
  unfold plain.padded_bss_loop
  refine LoopRun.run _ outs.val.length
    (fun n (k : Std.Usize) => k.val = n ∧ n ≤ outs.val.length ∧ ∀ i s, i < n → outs.val[i]? = some s → ¬Bss s)
    (fun (o : Option (Option Std.Usize)) => First outs (o.getD none)) ?_ 0 _
    ⟨rfl,Nat.zero_le _,fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  rintro n k ⟨rfl,le,no⟩
  unfold plain.padded_bss_loop.body
  have len : (Slice.len outs).val = outs.val.length := by simp
  by_cases more : k.val < outs.val.length
  swap
  · refine .inr ⟨none,by rw [ite_eq_right (by rw [UScalar.lt_equiv,len]; exact more)],by simp,fun _ s mem => ?_⟩
    obtain ⟨i,f⟩ := List.mem_iff_getElem?.mp mem
    exact no i s (by have := (List.getElem?_eq_some_iff.mp f).1; omega) f
  obtain ⟨s,at_⟩ : ∃ s, outs.val[k.val]? = some s := ⟨_,List.getElem?_eq_getElem more⟩
  obtain ⟨s',seek,is'⟩ := Straight.result (Slice.index_usize_spec outs k more)
  obtain rfl : s' = s := by rw [is']; exact (List.getElem?_eq_some_iff.mp at_).2
  obtain ⟨k',u1,u2,u3⟩ := LoopRun.up k (by omega)
  have on (miss : ¬Bss s') : k'.val = k.val + 1 ∧ k.val + 1 ≤ outs.val.length ∧
      ∀ i t, i < k.val + 1 → outs.val[i]? = some t → ¬Bss t := by
    refine ⟨u3,by omega,fun i t lt f => ?_⟩
    by_cases e : i = k.val
    · subst e
      obtain rfl := Option.some.inj (at_.symm.trans f)
      exact miss
    · exact no i t (by omega) f
  have size : (s'.size != 0#u64) = true ↔ s'.size.val ≠ 0 := by rw [bne_iff_ne,ne_eq,UScalar.eq_equiv]; rfl
  obtain ⟨b,run,isB⟩ := is_bss s'.name
  have name_ : b = true ↔ bytes s'.name = str ".bss" := by rw [isB,List.contains_iff_mem,List.mem_singleton]
  rw [ite_eq_left (by rw [UScalar.lt_equiv,len]; exact more)]
  simp only [seek,bind_ok]
  by_cases a : s'.size.val = 0
  · refine .inl ⟨k',?_,more,on fun h => h.2 a⟩
    rw [ite_eq_right (by rw [size]; simpa using a)]
    first | (rw [u1,bind_ok]) | (simp only [lift,bind_ok,u2]) | (simp only [u1,u2,lift,bind_ok])
  rw [ite_eq_left (size.mpr a)]
  simp only [run,bind_ok]
  cases b with
  | true =>
    exact .inr ⟨some (some k),by simp only [↓reduceIte],fun i e => by
      obtain rfl : k = i := by simpa using e
      exact ⟨s',at_,⟨name_.mp rfl,a⟩,fun j t lt f => no j t lt f⟩,by simp⟩
  | false =>
    refine .inl ⟨k',?_,more,on fun h => absurd (name_.mpr h.1) (by simp)⟩
    simp only [Bool.false_eq_true,↓reduceIte]
    first | (rw [u1,bind_ok]) | (simp only [lift,bind_ok,u2]) | (simp only [u1,u2,lift,bind_ok])

theorem found (outs : Slice Step.Section) (word : Std.U64) :
    ∃ r, plain.padded_bss outs word = ok r ∧ (r = none ∨ First outs r) ∧ (word.val ≠ 0 → First outs r) := by
  unfold plain.padded_bss
  by_cases z : word = 0#u64
  · exact ⟨none,by rw [ite_eq_left z],.inl rfl,fun h => absurd (by rw [z]; rfl) h⟩
  rw [ite_eq_right z]
  obtain ⟨o,run,first⟩ := searched outs
  refine ⟨o.getD none,?_,.inr first,fun _ => first⟩
  rw [run,bind_ok]
  cases o <;> rfl

/-- Only a `.bss` grows. -/
theorem named {outs : Slice Step.Section} {order : Slice LoadBody.Id} {ss : List Step.Section} (o : LoadBody.Ordered outs order ss)
    {rules : plain.Rules} {word : Std.U64} (chosen : plain.padded_bss outs word = ok rules.bss) {i : Nat} {s : Step.Section}
    (g : LoadBody.grows rules order i) (at_ : ss[i]? = some s) : bytes s.name = str ".bss" := by
  obtain ⟨r,run,first,-⟩ := found outs word
  obtain rfl : r = rules.bss := by rw [run] at chosen; simpa using chosen
  obtain ⟨id,here,is⟩ := g
  obtain ⟨n,isN,e⟩ := Option.map_eq_some_iff.mp is
  have first : First outs rules.bss := first.resolve_left (by rw [isN]; simp)
  obtain ⟨t,f,b,-⟩ := first.1 n isN
  have r := congrArg (·[i]?) o.row
  simp only [List.getElem?_map,here,at_,Option.map_some] at r
  have r := Option.some.inj r
  rw [← e,f] at r
  obtain rfl := Option.some.inj r
  exact b.1

#print axioms found
#print axioms named
end PaddedBss
