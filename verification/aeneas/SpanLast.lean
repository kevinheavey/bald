import ElfReplaceSpans
import Straight

/-! The binary search returns the last element which its test accepts. -/
open Aeneas Aeneas.Std Result ControlFlow bald_elf_replace_spans
namespace SpanLast

set_option linter.unusedSimpArgs false

variable {T F : Type} {inst : core.ops.function.Fn F T Bool} {f : F} {p : T → Bool}

/-- A test which accepts a prefix: with an element it also accepts everything before it. -/
abbrev Prefix (p : T → Bool) (l : List T) : Prop := l.Pairwise fun a b => p b → p a

private theorem halve (call : ∀ x, inst.call f x = ok (p x)) (s : Slice T) (long : 1 < s.val.length) :
    ∃ t : Slice T, last_eligible_loop.body inst f s = ok (cont t) ∧
      t.val = if p (s.val[s.val.length / 2]'(by omega)) then s.val.drop (s.val.length / 2)
        else s.val.take (s.val.length - s.val.length / 2) := by
  have run : last_eligible_loop.body inst f s ⦃ r => ∃ t : Slice T, r = cont t ∧
      t.val = if p (s.val[s.val.length / 2]'(by omega)) then s.val.drop (s.val.length / 2)
        else s.val.take (s.val.length - s.val.length / 2) ⦄ := by
    unfold last_eligible_loop.body
    have go : s.len > 1#usize := by simpa using long
    rw [ite_eq_left go]
    step as ⟨mid, hm⟩
    step as ⟨t, ht⟩
    simp only [call, bind_ok, bind_tc_ok]
    step as ⟨right, hr, _⟩
    obtain ⟨len, checked, wrapping, hl⟩ := Straight.minusSize s.len mid (by simp only [Slice.len_val, Slice.length] at hm ⊢; omega)
    simp only [lift, checked, wrapping, bind_ok, bind_tc_ok]
    step as ⟨left, he, _⟩
    simp [core.hint.select_unpredictable, ht, hm]
    split <;> simp_all [List.slice]
  obtain ⟨r, e, t, rfl, h⟩ := Straight.result run
  exact ⟨t, e, h⟩

private theorem run (call : ∀ x, inst.call f x = ok (p x)) (n : Nat) (s : Slice T) (small : s.val.length ≤ n)
    (order : Prefix p s.val) (head : ∃ x, s.val.head? = some x ∧ p x) :
    ∃ t : Slice T, last_eligible_loop inst s f = ok t ∧ t.val.head? = (s.val.filter p).getLast? := by
  induction n generalizing s with
  | zero =>
    obtain ⟨x, h, _⟩ := head
    rw [List.length_eq_zero_iff.mp (by omega : s.val.length = 0)] at h
    simp at h
  | succ n ih =>
    rw [last_eligible_loop, loop.eq_1]
    by_cases long : 1 < s.val.length
    · obtain ⟨t, body, is⟩ := halve call s long
      simp only [body, bind_ok, bind_tc_ok]
      rw [← last_eligible_loop]
      by_cases mid : p (s.val[s.val.length / 2]'(by omega))
      · simp only [mid, ite_true] at is
        have first : t.val.head? = some (s.val[s.val.length / 2]'(by omega)) := by
          rw [is, List.head?_drop, List.getElem?_eq_getElem]
        obtain ⟨u, e, same⟩ := ih t (by rw [is]; simp; omega) (is ▸ order.drop) ⟨_, first, mid⟩
        refine ⟨u, e, same.trans ?_⟩
        conv => rhs; rw [← List.take_append_drop (s.val.length / 2) s.val, List.filter_append]
        rw [is, List.getLast?_append]
        have kept : s.val[s.val.length / 2]'(by omega) ∈ (s.val.drop (s.val.length / 2)).filter p :=
          List.mem_filter.mpr ⟨by rw [← is]; exact List.mem_of_head? first, mid⟩
        cases h : (s.val.drop (s.val.length / 2)).filter p with
        | nil => simp [h] at kept
        | cons a l => simp [List.getLast?_cons]
      · simp only [mid, Bool.false_eq_true, ite_false] at is
        obtain ⟨x, h, px⟩ := head
        have first : t.val.head? = some x := by
          rw [is, List.head?_take, ite_eq_right (by omega), h]
        obtain ⟨u, e, same⟩ := ih t (by rw [is]; simp; omega) (is ▸ order.take) ⟨x, first, px⟩
        refine ⟨u, e, same.trans ?_⟩
        conv => rhs; rw [← List.take_append_drop (s.val.length - s.val.length / 2) s.val, List.filter_append]
        have none : (s.val.drop (s.val.length - s.val.length / 2)).filter p = [] := by
          rw [List.filter_eq_nil_iff]
          intro y mem py
          obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem mem
          rw [List.getElem_drop] at py
          simp only [List.length_drop] at lt
          by_cases same : s.val.length - s.val.length / 2 + i = s.val.length / 2
          · simp only [same] at py; exact mid py
          · exact mid (List.pairwise_iff_getElem.mp order _ _ (by omega) (by omega) (by omega) py)
        rw [is, none, List.append_nil]
    · have body : last_eligible_loop.body inst f s = ok (done s) := by
        have small : ¬ s.len > 1#usize := by simpa using long
        rw [last_eligible_loop.body, ite_eq_right small]
      simp only [body, bind_ok, bind_tc_ok]
      refine ⟨s, rfl, ?_⟩
      obtain ⟨x, h, px⟩ := head
      match e : s.val with
      | [] => simp [e] at h
      | [y] => simp [e] at h; simp [h, px]
      | _ :: _ :: _ => simp [e] at long

/-- For a test which accepts a prefix, of any length, the search returns the last element accepted. -/
theorem found (call : ∀ x, inst.call f x = ok (p x)) (s : Slice T) (order : Prefix p s.val) :
    last_eligible inst s f = ok (s.val.filter p).getLast? := by
  simp only [last_eligible, core.slice.Slice.first, bind_ok, bind_tc_ok]
  match h : s.val with
  | [] => simp [core.option.Try.branch, core.option.FromResidual.from_residual]
  | x :: l =>
    simp only [List.head?_cons, core.option.Try.branch, bind_ok, bind_tc_ok, call]
    by_cases px : p x
    · obtain ⟨t, e, same⟩ := run call _ s le_rfl order ⟨x, by simp [h], px⟩
      simp only [px, ite_true, e, bind_ok, bind_tc_ok, same, h]
    · have none : (x :: l).filter p = [] := by
        rw [List.filter_eq_nil_iff]
        intro y mem py
        rcases List.mem_cons.mp mem with rfl | later
        · exact px py
        · exact px ((List.pairwise_cons.mp (show Prefix p (x :: l) from h ▸ order)).1 y later py)
      simp [px, none]

#print axioms found
end SpanLast
