import WasmPlaceAll
import WasmLinkMeaning

/-! What `__start_` and `__stop_` bound: a run of segments is a `Walk` of the claim. -/
open Aeneas Aeneas.Std Result
open WasmLink.Meaning (Link Image Walk)
namespace WasmPlace

/-- A segment of a file is at `x`, with this alignment and size. -/
def Stands (l : Link) (im : Image) (p : Nat × Nat) (row : Nat × Nat) (x : Nat) : Prop :=
  ∃ info bytes fixups, l.segment? p.1 p.2 = some (info, bytes, fixups) ∧ row = (2^info.align, bytes.size) ∧ im.at (.data p.1 p.2 0) = some x

/-- Segments in order, each with its row and address. -/
inductive Stand (l : Link) (im : Image) : List (Nat × Nat) → List (Nat × Nat) → List Nat → Prop
  | nil : Stand l im [] [] []
  | cons {p row x ps rows xs} : Stands l im p row x → Stand l im ps rows xs → Stand l im (p :: ps) (row :: rows) (x :: xs)

/-- The start and the end of each segment. -/
def ends (rows : List (Nat × Nat)) (xs : List Nat) : List (Nat × Nat) := (rows.zip xs).map fun r => (r.2, r.2+r.1.2)

theorem Least.is {n m a : Nat} (h : Least n m a) : a = (n+m-1)/m*m := by
  obtain ⟨le, zero, lt⟩ := h
  obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero zero
  have pos : 0 < m := by omega
  have : (n+m-1)/m = k := by
    have : k*m = m*k := Nat.mul_comm ..
    exact (Nat.div_eq_iff pos).mpr ⟨by omega, by omega⟩
  rw [this, Nat.mul_comm]

private theorem Run.walk' {l : Link} {im : Image} {n e : Nat} {rows : List (Nat × Nat)} {xs : List Nat} (h : Run n rows xs e) :
    ∀ {ps}, Stand l im ps rows xs → Walk l im n ps e ∧ n ≤ e ∧ ∀ s ∈ ends rows xs, n ≤ s.1 ∧ s.2 ≤ e := by
  induction h with
  | nil => intro ps s; cases s; exact ⟨.done, Nat.le_refl _, by simp [ends]⟩
  | cons least _ ih =>
    intro ps s
    cases s with
    | cons one rest =>
      obtain ⟨info, bytes, fixups, seg, row, at_⟩ := one
      cases row
      obtain ⟨walk, le, all⟩ := ih rest
      have low := least.1
      refine ⟨.next seg at_ least.is walk, by omega, fun s mem => ?_⟩
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨low, le⟩
      · have := all s mem
        exact ⟨by omega, this.2⟩

/-- **A run between the first start and the last end of its segments** is what the claim says of the bounds of a section. -/
theorem Run.walk {l : Link} {im : Image} {n e : Nat} {rows : List (Nat × Nat)} {xs : List Nat} (h : Run n rows xs e) {ps} (stand : Stand l im ps rows xs)
    {a b : Nat} (low : ∀ s ∈ ends rows xs, a ≤ s.1) (first : ∃ s ∈ ends rows xs, s.1 = a) (high : ∀ s ∈ ends rows xs, s.2 ≤ b)
    (last : ∃ s ∈ ends rows xs, s.2 = b) : Walk l im a ps b := by
  cases h with
  | nil => obtain ⟨_, mem, _⟩ := first; simp [ends] at mem
  | @cons _ m k x rest xs _ least more =>
    -- The first segment has the lowest address, and the last one ends where the run does.
    cases stand with
    | cons one others =>
      obtain ⟨_, le, all⟩ := more.walk' others
      have here : x = a := by
        have := low (x, x+k) List.mem_cons_self
        obtain ⟨s, mem, rfl⟩ := first
        rcases List.mem_cons.mp mem with rfl | mem
        · rfl
        · have := (all s mem).1; simp only at *; omega
      subst here
      have there : e = b := by
        obtain ⟨s, mem, rfl⟩ := last
        have up : s.2 ≤ e := by
          rcases List.mem_cons.mp mem with rfl | mem
          · exact le
          · exact (all s mem).2
        refine Nat.le_antisymm ?_ up
        clear all up others one least mem
        have reach : ∀ {n rows xs e}, Run n rows xs e → ∀ {b}, n ≤ b → (∀ s ∈ ends rows xs, s.2 ≤ b) → e ≤ b := by
          intro n rows xs e h
          induction h with
          | nil => exact fun le _ => le
          | cons _ _ ih => exact fun _ all => ih (all _ List.mem_cons_self) fun s mem => all s (List.mem_cons_of_mem _ mem)
        exact reach more (high _ List.mem_cons_self) fun s mem => high s (List.mem_cons_of_mem _ mem)
      subst there
      have start : Run x ((m, k) :: rest) (x :: xs) e := .cons ⟨Nat.le_refl _, least.2.1, by have := least.2.2; have := least.1; omega⟩ more
      exact (start.walk' (.cons one others)).1

#print axioms Run.walk
end WasmPlace
