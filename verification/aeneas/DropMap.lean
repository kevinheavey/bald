import ResolveExtractPipeline
import PartialLoop
import LoopWalk

/-! The maps of `drop_defined_earlier`: for each name, the lowest position of a member that defines it. -/
open Aeneas Aeneas.Std Result ControlFlow bald_resolve_extract_pipeline
open std.collections.hash.map (HashMap)
namespace DropMap
open PartialLoop (bound)

abbrev Firsts := HashMap Std.Usize Std.Usize
def look (m : Firsts) (k : Std.Usize) : Option Std.Usize := (m.entries.find? fun e => decide (k = e.1)).map Prod.snd

theorem same {α : Type} {a b : α} (h : ok a = ok b) : a = b := ParseRun.same h
theorem eq_size (x y : Std.Usize) : core.cmp.EqUsize.partialEqInst.eq x y = ok (decide (x = y)) := by
  show ok _ = ok _
  simp

/-- `m'` has position `p` for the name, or a lower one that `m` had, and `m` is as before otherwise. -/
structure Lowers (m : Firsts) (k p : Std.Usize) (m' : Firsts) : Prop where
  source : ∀ e ∈ m'.entries, e ∈ m.entries ∨ e = (k, p)
  here : ∃ q, look m' k = some q ∧ q.val ≤ p.val
  rest : ∀ j q, look m j = some q → ∃ q', look m' j = some q' ∧ q'.val ≤ q.val

theorem look_mem {m : Firsts} {k q} (h : look m k = some q) : (k, q) ∈ m.entries := by
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
  have := List.find?_some he
  have : k = e.1 := by simpa using this
  subst this
  exact List.mem_of_find?_eq_some he

theorem find_other (j : Std.Usize) (x : Std.Usize × Std.Usize) : ∀ (es : List (Std.Usize × Std.Usize)) (n : Nat) (lt : n < es.length), decide (j = es[n].1) = false → x.1 = es[n].1 →
    (es.set n x).find? (fun e => decide (j = e.1)) = es.find? fun e => decide (j = e.1) := by
  intro es
  induction es with
  | nil => intro n lt; cases lt
  | cons y ys ih =>
    intro n lt ne same
    cases n with
    | zero =>
      rw [List.getElem_cons_zero] at ne same
      rw [List.set_cons_zero, List.find?_cons, List.find?_cons, same, ne]
    | succ n =>
      rw [List.getElem_cons_succ] at ne same
      rw [List.set_cons_succ, List.find?_cons, List.find?_cons, ih n (Nat.lt_of_succ_lt_succ lt) ne same]

/-- One entry of the map is lowered. -/
theorem lowers {F : Type} (inst : core.ops.function.FnOnce F Std.Usize (Unit × Std.Usize)) (f : F) {m : Firsts} {k p : Std.Usize} (min_ : ∀ v r, inst.call_once f v = ok r → r.2 = core.cmp.impls.OrdUsize.min v p)
    {e back e1 back1 i back2} (h1 : m.entry core.cmp.EqUsize k = ok (e, back)) (h2 : std.collections.hash.map.Entry.and_modify inst e f = ok (e1, back1))
    (h3 : std.collections.hash.map.Entry.or_insert e1 p = ok (i, back2)) : Lowers m k p (back (back1 (back2 i))) := by
  obtain ⟨es⟩ := m
  unfold HashMap.entry at h1
  rw [std.collections.hash.map.place.spec core.cmp.EqUsize k es (eq_size k)] at h1
  have h1 := (Straight.pass rfl _).symm.trans h1
  have h1 := same h1
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
  cases found : es.findIdx? (fun e => decide (k = e.1)) with
  | none =>
    rw [found] at h2
    have none_ : es.find? (fun e => decide (k = e.1)) = none := by simpa using found
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (same h2)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (same h3)
    show Lowers ⟨es⟩ k p ⟨(k, p) :: es⟩
    refine ⟨fun e he => ?_, ⟨p, by simp [look], Nat.le_refl _⟩, fun j q h => ?_⟩
    · rcases List.mem_cons.mp he with h | h
      · exact .inr h
      · exact .inl h
    · have ne : ¬j = k := by rintro rfl; simp [look, none_] at h
      exact ⟨q, by simpa [look, ne] using h, Nat.le_refl _⟩
  | some n =>
    rw [found] at h2
    obtain ⟨lt, at_, before⟩ := List.findIdx?_eq_some_iff_getElem.1 found
    have at_ : k = es[n].1 := by simpa using at_
    have first : es.find? (fun e => decide (k = e.1)) = some es[n] := List.find?_eq_some_iff_getElem.2 ⟨by simpa using at_, n, lt, rfl, fun j hj => by simpa using before j hj⟩
    unfold std.collections.hash.map.Entry.and_modify at h2
    dsimp only at h2
    rw [List.getElem?_eq_getElem lt] at h2
    dsimp only at h2
    obtain ⟨⟨_, v⟩, call, h2⟩ := bound h2
    have low := min_ _ _ call
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (same h2)
    unfold std.collections.hash.map.Entry.or_insert at h3
    dsimp only at h3
    rw [List.getElem?_set_self lt] at h3
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (same h3)
    dsimp only at low
    show Lowers ⟨es⟩ k p ⟨((es.set n (es[n].1, v)).set n (es[n].1, v))⟩
    rw [List.set_set]
    have small : v.val ≤ es[n].2.val ∧ v.val ≤ p.val ∧ (v = es[n].2 ∨ v = p) := by
      rw [low]; unfold core.cmp.impls.OrdUsize.min; split <;> rename_i h
      · have h : p.val < es[n].2.val := h
        exact ⟨by omega, Nat.le_refl _, .inr rfl⟩
      · have h : ¬p.val < es[n].2.val := h
        exact ⟨Nat.le_refl _, by omega, .inl rfl⟩
    have here : look ⟨es.set n (es[n].1, v)⟩ k = some v := by
      have : (es.set n (es[n].1, v)).find? (fun e => decide (k = e.1)) = some (es[n].1, v) :=
        List.find?_eq_some_iff_getElem.2 ⟨by simpa using at_, n, by simpa using lt, by simp, fun j hj => by
          have := before j hj
          rw [List.getElem_set_ne (by omega)]; simpa using this⟩
      simp [look, this]
    refine ⟨fun e he => ?_, ⟨v, here, small.2.1⟩, fun j q h => ?_⟩
    · rcases List.mem_or_eq_of_mem_set he with h | rfl
      · exact .inl h
      · rcases small.2.2 with e | e
        · exact .inl (by rw [e]; exact List.getElem_mem lt)
        · exact .inr (by rw [e, ← at_])
    · by_cases c : j = k
      · subst c
        have : q = es[n].2 := by simpa [look, first] using h.symm
        exact ⟨v, here, by rw [this]; exact small.1⟩
      · have other : look ⟨es.set n (es[n].1, v)⟩ j = look ⟨es⟩ j := by
          unfold look
          exact congrArg (Option.map Prod.snd) (find_other j (es[n].1, v) es n lt (by rw [← at_]; simpa using c) rfl)
        exact ⟨q, by rw [other]; exact h, Nat.le_refl _⟩
#print axioms lowers
end DropMap
