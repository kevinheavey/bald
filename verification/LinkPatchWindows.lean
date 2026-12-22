import RelrStore

/-! The in-place window program used by bald-output-patch-windows.
Offsets in the protected list are relative to the start of this copy.
Copy the complement from the new input and retain the protected bytes
from the previous output. The lengths and number of windows are arbitrary. -/
namespace LinkPatch
open Relr.Store

structure Window where
  start : Nat
  stop : Nat

def valid (n : Nat) : Nat → List Window → Bool
  | atByte, [] => decide (atByte ≤ n)
  | atByte, w :: ws =>
    decide (atByte ≤ w.start ∧ w.start ≤ w.stop ∧ w.stop ≤ n) && valid n w.stop ws

def protectedAt (windows : List Window) (i : Nat) :=
  windows.any fun w => decide (w.start ≤ i ∧ i < w.stop)

def gap (base : Nat) (input : List Nat) (lo hi : Nat) : List Write :=
  if lo < hi then [⟨base+lo,(input.drop lo).take (hi-lo)⟩] else []

def copies (base : Nat) (input : List Nat) : Nat → List Window → List Write
  | pos, [] => gap base input pos input.length
  | pos, w::ws => gap base input pos w.start ++ copies base input w.stop ws

private theorem gap_byte (f : File) (base : Nat) (input : List Nat) {lo hi i : Nat}
    (bound : hi ≤ input.length) (inside : i < input.length) :
    queue f (gap base input lo hi) (base+i) =
      if lo ≤ i ∧ i < hi then input[i] else f (base+i) := by
  by_cases sep : lo < hi
  · rw [gap,ite_eq_left sep,queue_cons,queue_nil]
    have len : ((input.drop lo).take (hi-lo)).length = hi-lo := by
      rw [List.length_take,List.length_drop]; omega
    split
    · rename_i here
      rw [changed _ _ _ (by simp only [len]; omega)]
      simp only [List.getElem_take,List.getElem_drop]
      congr 1
      omega
    · exact unchanged _ _ _ (by simp only [len]; omega)
  · simp [gap,sep,show ¬(lo ≤ i ∧ i < hi) by omega]

private theorem starts {n pos i : Nat} {ws : List Window}
    (ok : valid n pos ws) (hit : protectedAt ws i) : pos ≤ i := by
  induction ws generalizing pos with
  | nil => contradiction
  | cons w ws ih =>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
    simp only [protectedAt,List.any_cons,Bool.or_eq_true,decide_eq_true_eq] at hit
    rcases hit with here | later
    · omega
    · have := ih ok.2 later
      omega

theorem byte (f : File) (base : Nat) (input : List Nat) {pos : Nat} {windows : List Window}
    (ok : valid input.length pos windows) (i : Nat) (inside : i < input.length) :
    queue f (copies base input pos windows) (base+i) =
      if i < pos ∨ protectedAt windows i then f (base+i) else input[i] := by
  induction windows generalizing pos f with
  | nil =>
    rw [copies,gap_byte f base input (Nat.le_refl _) inside]
    simp [protectedAt,inside,← Nat.not_lt]
  | cons w ws ih =>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
    have bound := ok.1
    rw [copies,queue_append,ih _ ok.2,gap_byte _ _ input (by omega) inside]
    simp only [protectedAt,List.any_cons,Bool.or_eq_true,decide_eq_true_eq]
    by_cases later : protectedAt ws i
    · have := starts ok.2 later
      unfold protectedAt at later
      simp only [later,or_true,ite_true,show ¬ i < w.start by omega,and_false,ite_false]
    · unfold protectedAt at later
      simp only [later,Bool.false_eq_true,or_false]
      repeat' first | rfl | split | omega

private theorem gap_range {a b : Nat} {x : Write} (base : Nat) (input : List Nat)
    (lo : a ≤ input.length) (h : x ∈ gap base input a b) : base+a ≤ x.offset ∧ stop x ≤ base+input.length := by
  unfold gap at h
  split at h
  · simp only [List.mem_singleton] at h
    subst x
    simp only [stop,List.length_take,List.length_drop]
    omega
  · contradiction

theorem ranges (base : Nat) (input : List Nat) {pos : Nat} {windows : List Window}
    (ok : valid input.length pos windows) {x : Write} (h : x ∈ copies base input pos windows) :
    base+pos ≤ x.offset ∧ stop x ≤ base+input.length := by
  induction windows generalizing pos with
  | nil => exact gap_range base input (of_decide_eq_true ok) h
  | cons w ws ih =>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [copies,List.mem_append] at h
    rcases h with h | h
    · exact gap_range base input (by omega) h
    · obtain ⟨lo,hi⟩ := ih ok.2 h
      exact ⟨by omega,hi⟩

theorem outside (f : File) (base : Nat) (input : List Nat) {windows : List Window}
    (ok : valid input.length 0 windows) {p : Nat} (far : p < base ∨ base+input.length ≤ p) :
    queue f (copies base input 0 windows) p = f p := by
  apply frame
  intro x m
  obtain ⟨lo,hi⟩ := ranges base input ok m
  unfold stop at hi
  omega

/-- Even an unchanged caller can retain a protected byte only when the
new relocation requires its previous value. The complement must come
from the new source. This also handles an entirely protected section. -/
theorem requirements (old want : File) (base : Nat) (input : List Nat) {ws : List Window}
    (ok : valid input.length 0 ws) :
    (∀ i < input.length, queue old (copies base input 0 ws) (base+i) = want (base+i)) ↔
      (∀ i < input.length, protectedAt ws i → old (base+i) = want (base+i)) ∧
      ∀ (i : Nat) (h : i < input.length), ¬protectedAt ws i → input[i] = want (base+i) := by
  constructor
  · intro all
    constructor
    · intro i hi kept
      have same := all i hi
      rwa [byte old base input ok i hi,ite_eq_left (Or.inr kept)] at same
    · intro i hi copy
      have same := all i hi
      rwa [byte old base input ok i hi,ite_eq_right (by simp [copy])] at same
  · rintro ⟨kept,fromInput⟩ i hi
    rw [byte old base input ok i hi]
    simp only [Nat.not_lt_zero,false_or]
    split
    · exact kept i hi (by assumption)
    · exact fromInput i hi (by assumption)

end LinkPatch
