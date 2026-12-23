import SpanUnion

/-! Overlap questions about ranges, and the sweep which looks for two owners of one byte. -/
open Aeneas Aeneas.Std Result bald_elf_replace_spans
namespace SpanOverlap
open SpanUnion

set_option linter.unusedSimpArgs false

/-- Each range starts before the end of the other. A range of no size is a point, which a
range can still go around. -/
def Overlap (q r : Range) : Prop := q.1.val < r.1.val + r.2.val ∧ r.1.val < q.1.val + q.2.val

/-- The bound is exact for each address, also for an end above the address space. -/
theorem bound_exact (r : Range) (a : Std.U64) :
    ∃ c, before_end r.1 r.2 = ok c ∧
      before_end.closure.Insts.CoreOpsFunctionFnTupleU64Bool.call c a = ok (decide (a.val < r.1.val + r.2.val)) := by
  have spec := Std.U64.checked_add_bv_spec r.1 r.2
  have small : a.val < 2^64 := a.bv.isLt
  cases eq : Std.U64.checked_add r.1 r.2 with
  | none =>
    rw [eq] at spec
    refine ⟨none,by simp [before_end, lift, eq],?_⟩
    simp [before_end.closure.Insts.CoreOpsFunctionFnTupleU64Bool.call, core.option.Option.is_none_or]
    scalar_tac
  | some z =>
    rw [eq] at spec
    refine ⟨some z,by simp [before_end, lift, eq],?_⟩
    simp only at spec
    simp [before_end.closure.Insts.CoreOpsFunctionFnTupleU64Bool.call, core.option.Option.is_none_or,
      before_end.closure.closure.Insts.CoreOpsFunctionFnOnceTupleU64Bool.call_once, spec.2.1]

/-- Two entries which share a byte join to one which overlaps exactly what either overlaps. -/
theorem union_exact (a b q : Range) (x y : Occupied) (hx : entry a = some x) (hy : entry b = some y)
    (left : x.first.val ≤ y.last.val) (right : y.first.val ≤ x.last.val) :
    ∃ u, Occupied.union x y = ok u ∧
      ((u.first.val < q.1.val + q.2.val ∧ q.1.val ≤ u.last.val) ↔ Overlap q a ∨ Overlap q b) := by
  have ea := entry_exact a
  have eb := entry_exact b
  rw [hx] at ea
  rw [hy] at eb
  have la := (ea.2.2 x.last).mp ⟨ea.2.1,le_rfl⟩
  have lb := (eb.2.2 y.last).mp ⟨eb.2.1,le_rfl⟩
  have qa := ea.2.2 q.1
  have qb := eb.2.2 q.1
  have low : (core.cmp.impls.OrdU64.min x.first y.first).val = min x.first.val y.first.val := by
    simp only [core.cmp.impls.OrdU64.min]
    split <;> rename_i h <;> simp at h <;> omega
  have high : (core.cmp.impls.OrdU64.max x.last y.last).val = max x.last.val y.last.val := by
    simp only [core.cmp.impls.OrdU64.max]
    split <;> rename_i h <;> simp at h <;> omega
  refine ⟨⟨core.cmp.impls.OrdU64.min x.first y.first,core.cmp.impls.OrdU64.max x.last y.last⟩,
    by simp only [Occupied.union, lift, bind_ok, bind_tc_ok],?_⟩
  simp only [low, high, Overlap]
  simp only [Within, Covers, ea.1, eb.1] at *
  omega

/-- When entries do not touch, the first one ending at or after the start of a question decides it
for that entry and for every later one. -/
theorem first_decides (a q : Range) (later : List Range) (x : Occupied) (hx : entry a = some x)
    (reach : q.1.val ≤ x.last.val) (after : ∀ b ∈ later, x.last.val < b.1.val) :
    x.first.val < q.1.val + q.2.val ↔ ∃ r ∈ a :: later, Overlap q r := by
  have ea := entry_exact a
  rw [hx] at ea
  have la := (ea.2.2 x.last).mp ⟨ea.2.1,le_rfl⟩
  have qa := ea.2.2 q.1
  simp only [Within, Covers, ea.1] at *
  constructor
  · intro h
    refine ⟨a,by simp,?_⟩
    simp only [Overlap]
    omega
  · rintro ⟨r,mem,o⟩
    simp only [Overlap] at o
    rcases List.mem_cons.mp mem with rfl | m
    · exact o.2
    · have := after r m
      omega

/-- The first point above the start of a question decides it for all the later ones. -/
theorem first_point (q : Range) (p : Std.U64) (later : List Std.U64) (above : q.1.val < p.val)
    (order : ∀ t ∈ later, p.val < t.val) :
    (1 < q.2.val ∧ p.val - q.1.val < q.2.val) ↔ ∃ t ∈ p :: later, Overlap q (t,0#u64) := by
  constructor
  · rintro ⟨_,h⟩
    refine ⟨p,by simp,?_⟩
    simp only [Overlap, UScalar.ofNat_self_val]
    omega
  · rintro ⟨t,mem,o⟩
    simp only [Overlap, UScalar.ofNat_self_val] at o
    rcases List.mem_cons.mp mem with rfl | m
    · omega
    · have := order t m
      omega

/-- An entry with its owner, as the sweep visits it. -/
abbrev Owned := Std.U64 × Std.U64 × Std.Usize

/-- Another owner has a byte at or after `at`, where all the entries seen start no later. -/
def Held (active : Option (Std.Usize × Std.U64)) (first owner : Nat) : Prop :=
  ∃ o ∈ active, o.1.val ≠ owner ∧ first ≤ o.2.val

/-- One step reports a conflict exactly if another owner still has a byte there. Otherwise its
state answers every later question as the state before it and the new entry do together. -/
theorem step_exact (active : Option (Std.Usize × Std.U64)) (e : Owned) :
    ∃ hit next, owner_conflict active e.1 e.2.1 e.2.2 = ok (hit,next) ∧
      (hit = true ↔ Held active e.1.val e.2.2.val) ∧
      (hit = false → ∀ first owner : Nat, e.1.val ≤ first →
        (Held next first owner ↔ Held active first owner ∨ (e.2.2.val ≠ owner ∧ first ≤ e.2.1.val))) := by
  obtain ⟨start,last,own⟩ := e
  cases active with
  | none => exact ⟨false,_,rfl,by simp [Held],fun _ f o _ => by simp [Held]⟩
  | some p =>
    obtain ⟨before,stop⟩ := p
    by_cases near : start ≤ stop
    · simp only [owner_conflict, uncurry, near, ite_true]
      by_cases other : before = own
      · subst other
        refine ⟨false,some (before,core.cmp.impls.OrdU64.max stop last),by simp [lift],by simp [Held],fun _ f o _ => ?_⟩
        have high : (core.cmp.impls.OrdU64.max stop last).val = max stop.val last.val := by
          simp only [core.cmp.impls.OrdU64.max]
          split <;> rename_i h <;> simp at h <;> omega
        simp only [Held, Option.mem_def, Option.some.injEq, exists_eq_left', high]
        omega
      · have apart : before.val ≠ own.val := fun h => other (UScalar.eq_of_val_eq h)
        refine ⟨true,some (before,stop),by simp [other],?_,by simp⟩
        have near : start.val ≤ stop.val := near
        simp [Held, apart, near]
    · simp only [owner_conflict, uncurry, near, ite_false]
      have near : ¬ start.val ≤ stop.val := near
      refine ⟨false,_,rfl,by simp [Held, near],fun _ f o after => ?_⟩
      simp only [Held, Option.mem_def, Option.some.injEq, exists_eq_left']
      omega

#print axioms bound_exact
#print axioms union_exact
#print axioms first_decides
#print axioms first_point
#print axioms step_exact
end SpanOverlap
