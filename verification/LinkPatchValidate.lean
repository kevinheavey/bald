import LinkPatchPartition

/-! Same-size Window validation. Each section contributes one immutable
input slice and reserves its whole nonempty output interval, including
all protected bytes. Empty sections have no destination to reserve. -/
namespace LinkPatch.Validation
open Partition

def checkedEnd (host start len limit : Nat) :=
  (if start + len ≤ host then some (start + len) else none).filter (· ≤ limit)

theorem checked_iff {host start len limit stop : Nat} (small : limit ≤ host) :
    checkedEnd host start len limit = some stop ↔
      start + len ≤ limit ∧ stop = start + len := by
  unfold checkedEnd
  split <;> simp [Option.filter] <;> omega

theorem end_eq {host limit} (small : limit ≤ host) (start len : Nat) :
    checkedEnd host start len limit =
      if start + len ≤ limit then some (start + len) else none := by
  unfold checkedEnd
  by_cases h : start + len ≤ limit
  · simp [Option.filter,h,Nat.le_trans h small]
  · by_cases wide : start + len ≤ host <;> simp [Option.filter,h,wide]

def scan (size previous : Nat) : List Window → Bool
  | [] => true
  | w::ws =>
    if w.start < previous then false
    else if w.stop < w.start then false
    else if w.stop > size then false
    else scan size w.stop ws

theorem scan_eq {n prev : Nat} (ok : prev ≤ n) (ws : List Window) :
    scan n prev ws = valid n prev ws := by
  induction ws generalizing prev with
  | nil => simp [scan,valid,ok]
  | cons w ws ih =>
    rw [scan,valid]
    by_cases pass : prev ≤ w.start ∧ w.start ≤ w.stop ∧ w.stop ≤ n
    · rw [ih pass.2.2]
      simp [pass,show ¬w.start < prev by omega,show ¬w.stop < w.start by omega,
        show ¬w.stop > n by omega]
    · simp only [pass,decide_false,Bool.false_and]
      split <;> first | rfl | split <;> first | rfl | split <;> first | rfl | omega

structure Proposal where
  base : Nat
  size : Nat
  data : List Nat
  src : Nat
  windows : List Window

def Proposal.copy (p : Proposal) : Copy :=
  ⟨p.base,(p.data.drop p.src).take p.size,p.windows⟩

def Proposal.check (p : Proposal) (host limit : Nat) : Option Copy := do
  guard (p.base ≤ host)
  guard (p.size ≤ host)
  let stop ← checkedEnd host p.base p.size limit
  let last ← checkedEnd host p.src (stop-p.base) p.data.length
  let slot ← checkedEnd host p.base ((stop-p.base).max 0) limit
  guard (slot ≤ stop)
  guard (scan (stop-p.base) 0 p.windows)
  return ⟨p.base,(p.data.drop p.src).take (last-p.src),p.windows⟩

theorem verified {p : Proposal} {host limit : Nat} (output : limit ≤ host)
    (input : p.data.length ≤ host) (c : Copy) :
    p.check host limit = some c ↔
      p.base + p.size ≤ limit ∧ p.src + p.size ≤ p.data.length ∧
      valid p.size 0 p.windows ∧ c = p.copy := by
  by_cases fits : p.base + p.size ≤ limit
  · have small : p.base ≤ host ∧ p.size ≤ host := by omega
    by_cases room : p.src + p.size ≤ p.data.length
    · by_cases safe : valid p.size 0 p.windows
      · simp [Proposal.check,guard,end_eq output,end_eq input,small,fits,room,
          scan_eq (Nat.zero_le _),safe,Proposal.copy]
        exact eq_comm
      · simp [Proposal.check,guard,end_eq output,end_eq input,small,fits,room,
          scan_eq (Nat.zero_le _),safe]
        intro no
        cases no
    · simp [Proposal.check,guard,end_eq output,end_eq input,small,fits,room]
  · by_cases a : p.base ≤ host <;> by_cases b : p.size ≤ host <;>
      simp [Proposal.check,guard,end_eq output,a,b,fits]

theorem ready {p : Proposal} {host limit : Nat} {c}
    (output : limit ≤ host) (input : p.data.length ≤ host)
    (pass : p.check host limit = some c) :
    c.ready limit ∧ c.input.length = p.size ∧ c.base = p.base ∧
      c.input = (p.data.drop p.src).take p.size ∧ c.windows = p.windows := by
  obtain ⟨le,room,valid,rfl⟩ := (verified output input c).mp pass
  have size : ((p.data.drop p.src).take p.size).length = p.size := by
    rw [List.length_take,List.length_drop]
    omega
  simp [Proposal.copy,Copy.ready,size,le,valid]

def overlaps : List Copy → Bool
  | [] | [_] => false
  | x::y::xs => decide (y.base < finish x) || overlaps (y::xs)

theorem neighbors_eq (xs : List Copy) : (!overlaps xs) = neighbors xs := by
  match xs with
  | [] => rfl
  | [_] => rfl
  | x::y::ys =>
    rw [overlaps,neighbors,Bool.not_or,neighbors_eq (y::ys)]
    have lt : (!decide (y.base < finish x)) = decide (finish x ≤ y.base) := by
      by_cases h : y.base < finish x
      · simp [h,show ¬finish x ≤ y.base by omega]
      · simp [h,show finish x ≤ y.base by omega]
    rw [lt]
termination_by xs.length

def finishPlan (sort : List Copy → List Copy) (xs : List Copy) : Option (List Copy) :=
  if overlaps (sort xs) then none else some xs

theorem accepted {sort xs} (order : Ordered (sort xs) xs) {ys} :
    finishPlan sort xs = some ys ↔ (Parallel.tasks xs).Pairwise Parallel.Separated ∧ xs = ys := by
  rw [← sorted order.1 order.2,← neighbors_eq]
  unfold finishPlan
  cases overlaps (sort xs) <;> simp

end LinkPatch.Validation
