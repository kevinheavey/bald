import PlannerSpans
import RelrPlannerMir

open Aeneas Aeneas.Std Result ControlFlow bald_elf_replace_spans
namespace Relr.Planner.Extracted

def span (x : Occupied) : Span := ⟨x.first.val, x.last.val⟩

theorem make (start size : Std.U64) (code : Bool) :
    Occupied.new start size ⦃ out => out.map span = occupied ⟨start.val, size.val, code⟩ ⦄ := by
  have spec := Std.U64.checked_sub_bv_spec size 1#u64
  cases eq : Std.U64.checked_sub size 1#u64 <;> rw [eq] at spec <;> simp at spec
  · simp [Occupied.new, eq, spec, core.option.Try.branch, core.option.FromResidual.from_residual,
      lift, occupied]
  · rename_i n
    have h : (core.num.U64.saturating_add start n).val = min (2^64 - 1) (start.val + n.val) := by
      unfold core.num.U64.saturating_add UScalar.saturating_add
      rw [UScalar.max_def]
      change (BitVec.ofNat 64 (min (2^64 - 1) (start.val + n.val))).toNat = _
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp [Occupied.new, eq, core.option.Try.branch, lift, occupied, span, h, spec.2.1, show size.val ≠ 0 by omega]

theorem join (c x : Occupied) (xs : List Span) :
    Occupied.join_if_connected c x ⦃ joined cur =>
      merge (span c) (span x :: xs) =
        if joined then merge (span cur) xs else span cur :: merge (span x) xs ⦄ := by
  have h : (core.num.U64.saturating_sub x.first 1#u64).val = x.first.val - 1 := by
    change (BitVec.ofNat 64 (max 0 (x.first.val - 1))).toNat = _
    have lim : x.first.val < 2^64 := x.first.bv.isLt
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.max_eq_right (by omega)]
  simp [Occupied.join_if_connected, lift, merge, span, h]
  split <;> simp_all

abbrev test := Spans.contains.closure.Insts.CoreOpsFunctionFnTupleShared2OccupiedBool

theorem probe (a : Std.U64) (s : Slice Occupied) (long : 1 < s.val.length) :
    last_eligible_loop.body test a s ⦃ r =>
      ∃ t, r = cont t ∧
        let k := s.val.length / 2
        t.val = if (s.val[k]'(by omega)).first.val ≤ a.val then
          s.val.drop k else s.val.take (s.val.length - k) ⦄ := by
  unfold last_eligible_loop.body
  have go : s.len > 1#usize := by simpa using long
  rw [ite_eq_left go]
  step as ⟨mid, hm⟩
  step as ⟨t, ht⟩
  simp only [Spans.contains.closure.Insts.CoreOpsFunctionFnTupleShared2OccupiedBool.call, bind_ok]
  step as ⟨right, hr, _⟩
  step as ⟨len, hl, _⟩
  step as ⟨left, he, _⟩
  simp [core.hint.select_unpredictable, ht, hm]
  split <;> simp_all [List.slice]

def found (a : Std.U64) (s : Slice Occupied) : Bool :=
  s.val.head?.any fun x => decide (a.val ≤ x.last.val)

theorem run (a : Std.U64) (fuel : Nat) (s : Slice Occupied)
    (enough : s.val.length ≤ fuel) (nonempty : 0 < s.val.length) :
    last_eligible_loop test s a ⦃ t => found a t = search a.val fuel (s.val.map span) ⦄ := by
  induction fuel generalizing s with
  | zero => omega
  | succ n ih =>
    rw [last_eligible_loop, loop.eq_1, search, List.length_map]
    by_cases long : 1 < s.val.length
    · rw [ite_eq_left long]
      refine WP.spec_bind (probe a s long) ?_
      rintro _ ⟨u, rfl, step⟩
      have len : u.val.length = s.val.length - s.val.length / 2 := by
        rw [step]
        split <;> simp
      have next := ih u (by omega) (by omega)
      apply WP.spec_mono next
      intro v hv
      rw [hv, step]
      simp only [List.getElem!_eq_getElem?_getD, List.getElem?_map]
      rw [List.getElem?_eq_getElem (by omega)]
      simp only [Option.map_some, Option.getD_some, span]
      split <;> rename_i h <;> simp [h, List.map_drop, List.map_take]
    · have small : ¬s.len > 1#usize := by simpa using long
      simp [last_eligible_loop.body, small, long, found]
      cases s.val.head? <;> rfl

theorem lookup (v : Spans) (a : Std.U64) :
    Spans.contains v a = ok (contains (v.val.map span) a.val) := by
  simp only [Spans.contains, last_eligible, core.slice.Slice.first, contains, List.length_map,
    List.head?_map, bind_ok]
  cases h : v.val.head? with
  | none =>
    simp [alloc.vec.Vec.deref, h, core.option.Try.branch, core.option.FromResidual.from_residual,
      core.option.Option.is_some_and]
  | some x =>
    simp [alloc.vec.Vec.deref, h, core.option.Try.branch,
      Spans.contains.closure.Insts.CoreOpsFunctionFnTupleShared2OccupiedBool.call, span]
    split <;> rename_i c
    · have ne : 0 < v.val.length := by cases hx : v.val <;> simp_all
      have out := run a v.val.length (alloc.vec.Vec.deref v) (by simp [alloc.vec.Vec.deref])
        (by simpa [alloc.vec.Vec.deref] using ne)
      cases e : last_eligible_loop test (alloc.vec.Vec.deref v) a <;> rw [e] at out <;> simp at out
      rename_i u
      unfold test alloc.vec.Vec.deref at e
      simp only [found, alloc.vec.Vec.deref, Slice.from_val] at out
      simp [e, c, core.option.Option.is_some_and,
        Spans.contains.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared1OccupiedBool.call_once]
      rw [← out]
      cases u.val.head? <;> rfl
    · simp [core.option.Option.is_some_and, c]

#print axioms make
#print axioms join
#print axioms lookup
end Relr.Planner.Extracted
