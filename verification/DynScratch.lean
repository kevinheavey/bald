import DynPltX86Image
import DynScratchMir

/-! Synthetic streams share one scratch span per output section identity. -/
namespace Relr.Dynamic.Scratch
open Store

structure Section where
  base : Nat
  size : Nat
  omitted : Bool

structure Plan where
  code : Nat
  got : Nat
  rel : Nat
  sec : Nat → Section
  needs : Nat × Nat × Nat

namespace Plan
variable (p : Plan)

def used (i : Nat) := i = p.code ∨ i = p.got ∨ i = p.rel

def cap (i : Nat) :=
  let req := max (if i = p.code then p.needs.1 else 0)
    (max (if i = p.got then p.needs.2.1 else 0) (if i = p.rel then p.needs.2.2 else 0))
  Mir.space req (p.sec i).size (!(p.sec i).omitted)

def next := p.cap p.code + if Mir.reuse (p.got == p.code) then 0 else p.cap p.got

def pos (i : Nat) :=
  if i = p.code then 0 else if i = p.got then p.cap p.code else p.next

def total := p.next + if Mir.reuse (p.rel == p.code || p.rel == p.got) then 0 else p.cap p.rel

def passes := [(p.code,false),(p.got,p.got == p.code),(p.rel,p.rel == p.code || p.rel == p.got)]

def jobs (guard : Bool → Bool → Bool) := p.passes.filterMap fun (i,dup) =>
  if guard (p.sec i).omitted dup then some i else none

def live := p.jobs Mir.seed

theorem same : p.jobs Mir.restore = p.live := rfl

theorem included (i : Nat) : i ∈ p.live ↔ p.used i ∧ (p.sec i).omitted = false := by
  simp [live,jobs,List.mem_filterMap,passes,Mir.seed,used]

  constructor
  · rintro (⟨h,rfl⟩|⟨⟨h,_⟩,rfl⟩|⟨⟨h,_⟩,rfl⟩) <;> simp [h]
  · rintro ⟨(rfl|rfl|rfl),h⟩
    · exact .inl ⟨h,rfl⟩
    · by_cases g : p.got = p.code
      · simp_all
      · exact .inr (.inl ⟨⟨h,g⟩,rfl⟩)
    · by_cases r : p.rel = p.code <;> by_cases j : p.rel = p.got <;> simp_all

set_option maxHeartbeats 600000 in
theorem unique : p.live.Nodup := by
  by_cases g : p.got = p.code <;> by_cases r : p.rel = p.code <;> by_cases j : p.rel = p.got <;>
    simp_all [live,jobs,passes,Mir.seed]
  all_goals cases hg : (p.sec p.got).omitted <;> cases hr : (p.sec p.rel).omitted <;>
    cases hc : (p.sec p.code).omitted <;> simp_all [List.filterMap_cons,beq_iff_eq] <;> omega

theorem room : p.needs.1 ≤ p.cap p.code ∧ p.needs.2.1 ≤ p.cap p.got ∧
    p.needs.2.2 ≤ p.cap p.rel := by
  simp only [cap,Mir.space,if_true]
  omega

theorem omitted_size (i : Nat) (h : (p.sec i).omitted) :
    p.cap i ≤ max p.needs.1 (max p.needs.2.1 p.needs.2.2) := by
  simp only [cap,Mir.space,h, Bool.not_true,Bool.false_eq_true,if_false]
  repeat' split
  all_goals omega

theorem backed {i : Nat} (h : i ∈ p.live) : (p.sec i).size ≤ p.cap i := by
  simp only [cap,Mir.space,((p.included i).mp h).2]
  exact Nat.le_max_right _ _

theorem extent {i : Nat} (h : p.used i) : p.pos i + p.cap i ≤ p.total := by
  rcases h with rfl|rfl|rfl <;> simp [pos,total,next,Mir.reuse]
  all_goals by_cases g : p.got = p.code <;> by_cases r : p.rel = p.code <;> by_cases j : p.rel = p.got <;> simp_all <;> omega

theorem disjoint {i j : Nat} (hi : p.used i) (hj : p.used j) (ne : i ≠ j) :
    p.pos i + p.cap i ≤ p.pos j ∨ p.pos j + p.cap j ≤ p.pos i := by
  rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;>
    by_cases g : p.got = p.code <;> by_cases r : p.rel = p.code <;> by_cases j : p.rel = p.got <;>
    simp_all [pos,next,Mir.reuse] <;> omega

end Plan
end Relr.Dynamic.Scratch
