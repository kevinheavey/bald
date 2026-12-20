import RelrRustEncode
import RelrRustSettleMir
import RelrConvergence

/-!
The public encoder and layout settlement MIR, composed over any list
of placements. Only the changing reservation crosses a retry. The
returned payload includes the actual words observed by as_view.words.
-/
namespace Relr.RustSettle
open History Refinement Convergence Mir

theorem absent (hint w : Nat) (other : Bool) :
    settle hint none w other = (hint, if other then .ready none else .retry) := by
  cases other <;> rfl

/-- Single-pass theorem even for a misaligned reservation and a stale
hint. The length bound holds for Rust Vec<u64> and &[u64]. -/
theorem active {α : Type} (w : Nat) (hw : w = 4 ∨ w = 8) (hint available : Nat)
    (data : α) (length : α → Nat) (alloc : length data < 2^60) (other : Bool) :
    settleBy hint (some (available, data)) w other length =
      (max available (w * length data),
       if w * length data ≤ available ∧ other then .ready (some data) else .retry) := by
  have small : length data * w < 2^64 := by rcases hw with rfl | rfl <;> omega
  simp only [settleBy, bytes, Nat.mod_eq_of_lt small]
  rw [Nat.mul_comm (length data)]
  by_cases enough : w * length data ≤ available
  · cases other <;> simp [enough, Nat.not_lt.mpr enough]
  · cases other <;> simp [enough, Nat.lt_of_not_le enough]

abbrev Sorter := List Nat → List Nat

/-- The incoming hint and available space are measured in bytes. -/
def attempt (sort : Sorter) (w hint : Nat) (p : Placement) : Option (Nat × Pass (List Nat)) := do
  let data ← (RustEncode.Mir.encode sort w p.sites).2
  return settle hint (some (hint, data)) w p.otherFit

def ValidInput (w cap : Nat) (p : Placement) :=
  Valid w cap p ∧ p.sites.length < 2^60

theorem attempted (sort : Sorter) (hs : RustEncode.Sorts sort) (w : Nat)
    (hw : w = 4 ∨ w = 8) (slots cap : Nat) (small : cap < 2^60)
    (p : Placement) (valid : ValidInput w cap p) :
    attempt sort w (w*slots) p =
      some (w * max slots (size w p),
        if fits w slots p then .ready (some (canonicalEncoder w p.sites)) else .retry) := by
  have parity : p.sites.all (fun x => x % 2 == 0) := by
    simp [List.all_eq_true]
    exact fun x h => (valid.1.2 x h).1
  have fit : ∀ x ∈ p.sites, x < 2^64 := by
    intro x h
    have hx := (valid.1.2 x h).2
    rcases hw with rfl | rfl <;> omega
  have alloc : size w p < 2^60 := Nat.lt_of_le_of_lt (bounded w hw p valid.1) small
  have len := valid.2
  have compare : w * size w p ≤ w * slots ↔ size w p ≤ slots := by
    rcases hw with rfl | rfl <;> omega
  unfold attempt
  rw [RustEncode.public w hw sort hs _ (by omega) fit, ite_eq_left parity]
  change some (settleBy (w*slots) (some (w*slots, canonicalEncoder w p.sites)) w p.otherFit count) = _
  rw [active w hw _ _ (canonicalEncoder w p.sites) count alloc, Nat.mul_max_mul_left]
  have feasible : fits w slots p ↔ size w p ≤ slots ∧ p.otherFit := by
    rw [fits, Bool.and_eq_true]
    exact and_congr decide_eq_true_iff Iff.rfl
  simp only [feasible, count, size] at compare ⊢
  simp [compare]

abbrev Output := Nat × Placement × List Nat

/-- None outside the pair denotes a failed encoder or missing payload.
None inside the pair denotes ordinary exhaustion of the attempts. -/
def run (sort : Sorter) (w : Nat) : Nat → List Placement → Option (List Status × Option Output)
  | _, [] => some ([], none)
  | hint, p :: ps => do
    let (next, pass) ← attempt sort w hint p
    match pass with
    | .retry =>
      let (rs, result) ← run sort w next ps
      return (.retry next :: rs, result)
    | .ready none => none
    | .ready (some data) =>
      return ([.published next], some (next, p, words (view data)))

def forecast (w : Nat) (selected : Option (Nat × Placement)) : Option Output :=
  selected.map fun (n,p) => (w * n, p, canonicalEncoder w p.sites)

/-- Every intermediate hint and every winning word, with no assumption
that site counts, order or addends stay fixed across passes. -/
theorem history (sort : Sorter) (hs : RustEncode.Sorts sort) (w : Nat)
    (hw : w = 4 ∨ w = 8) (slots cap : Nat) (small : cap < 2^60)
    (room : w*slots < 2^64) (ps : List Placement) (valid : ∀ p ∈ ps, ValidInput w cap p) :
    run sort w (w*slots) ps = some (reports w slots ps, forecast w (winner w slots ps)) := by
  induction ps generalizing slots with
  | nil => rfl
  | cons p ps ih =>
    rw [List.forall_mem_cons] at valid
    simp only [run, attempted sort hs w hw slots cap small p valid.1, reports, winner]
    by_cases current : fits w slots p
    · have le : size w p ≤ slots := by simp [fits] at current; exact current.1
      rw [Nat.max_eq_left le]
      simp [current, forecast, words, view]
    · have bound := bounded w hw p valid.1.1
      have next : w * max slots (size w p) < 2^64 := by
        rcases hw with rfl | rfl <;> omega
      simp [current, ih _ next valid.2]

theorem converges (sort : Sorter) (hs : RustEncode.Sorts sort) (w : Nat)
    (hw : w = 4 ∨ w = 8) (slots cap : Nat) (small : cap < 2^60)
    (room : w*slots < 2^64) (ps : List Placement) (valid : ∀ p ∈ ps, ValidInput w cap p)
    (budget : cap - slots + (ps.filter (fun p => !p.otherFit)).length < ps.length) :
    ∃ n p, winner w slots ps = some (n,p) ∧ p ∈ ps ∧ p.otherFit ∧ size w p ≤ n ∧
      run sort w (w*slots) ps = some (reports w slots ps, some (w*n, p, canonicalEncoder w p.sites)) := by
  have all := fun p hp => (valid p hp).1
  obtain ⟨⟨n,p⟩, won⟩ := settles w hw cap slots ps all budget
  obtain ⟨mem, _, fit, other⟩ := winner_valid w cap slots ps all won
  exact ⟨n,p,won,mem,other,fit, by rw [history sort hs w hw slots cap small room ps valid, won]; rfl⟩

end Relr.RustSettle
