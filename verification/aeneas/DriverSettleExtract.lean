import DriverSettleExtractMir

/-! Run with python3 verification/driver_settle_extract.py. The generated
module comes from the two functions in bald-output-oversized. The outer
Option records arithmetic failure, the Bool observes a call to replace.
The inner Result projects (file, prepared_map, current_len) at the caller
before sizing and map_output. File and map identities are arbitrary. -/
namespace DriverSettleExtract

abbrev top : Nat := 2^64 - 1

def worth (p i : Nat) : Bool :=
  decide ((16 * i ≤ p ∨ p = top) ∧ i + 33554432 ≤ p)

theorem subtraction_safe {p i : Nat} (hi : i ≤ top)
    (guard : min (i * 16) top ≤ p) : i ≤ p := by
  omega

theorem threshold {p i : Nat} (hp : p ≤ top) (hi : i ≤ top) :
    oversized p i = some (worth p i) := by
  unfold top at *
  unfold oversized worth top
  split
  · rename_i h
    have safe := subtraction_safe hi h
    have wrap : (p + 2^64 - i) % 2^64 = p - i := by omega
    first
    | rw [ite_eq_left (And.intro safe (by decide : 20 < (64 : Nat)))]
    | rw [wrap]
    rw [show (32 * 2^20) % 2^64 = (33554432 : Nat) by decide]
    by_cases excess : 33554432 ≤ p - i
    · rw [decide_eq_true excess, decide_eq_true (by omega)]
    · rw [decide_eq_false excess, decide_eq_false (by omega)]
  · rename_i h
    rw [decide_eq_false (by omega)]

theorem max_prepared {i : Nat} (hi : i ≤ top) :
    oversized top i = some (decide (i ≤ top - 33554432)) := by
  rw [threshold (Nat.le_refl _) hi]
  simp [worth, top]

theorem max_image {p : Nat} (hp : p ≤ top) : oversized p top = some false := by
  rw [threshold hp (Nat.le_refl _)]
  simp [worth, show ¬ top + 33554432 ≤ p by omega]

variable {F M T P E D : Type}
  {metadata : F → Except E D} {size : D → Nat}
  {replace : Opened F M → T → P → Bool × Opened F M}
  {file : F} {prepared_map : Option M} {reused embedded : Bool}
  {image : Nat} {tx : T} {path : P} {d : D}

theorem metadata_error {e : E} (err : metadata file = .error e) :
    settle metadata size embedded replace file prepared_map reused image tx path =
      some (false, .error e) := by
  simp [settle, err]

theorem skipped (ok : metadata file = .ok d)
    (skip : embedded = true ∨ reused = true ∨ prepared_map = none) :
    settle metadata size embedded replace file prepared_map reused image tx path =
      some (false, .ok (file, prepared_map, size d)) := by
  rcases skip with h | h | h <;> simp [settle, ok, h] <;> split <;> simp_all

theorem ordinary_no_map (ok : metadata file = .ok d) :
    settle metadata size false replace file none reused image tx path =
      some (false, .ok (file, none, size d)) :=
  skipped ok (.inr (.inr rfl))

/-- Prepared fresh output. The attempted branch exposes the exact input
to replace and both projections of its post-state, without any contract. -/
theorem prepared (ok : metadata file = .ok d) (hp : size d ≤ top)
    (hi : image ≤ top) (m : M) :
    settle metadata size false replace file (some m) false image tx path =
      if worth (size d) image then
        let r := replace ⟨file, false, some m⟩ tx path
        some (true, .ok (r.2.file, r.2.prepared_map, if r.1 then 0 else size d))
      else some (false, .ok (file, some m, size d)) := by
  simp [settle, ok, threshold hp hi]

/-- Only the actual call arguments matter. Failure preserves the incoming
file and map. Success provides the indicated empty file with no mapping.
No assertion about the OS, path ownership or freshness is needed here. -/
theorem map_output_input (ok : metadata file = .ok d) (hp : size d ≤ top)
    (hi : image ≤ top) (m : M) (length : F → Nat) (measured : size d = length file)
    (contract :
      replace ⟨file, false, some m⟩ tx path = (false, ⟨file, false, some m⟩) ∨
      ∃ fresh, length fresh = 0 ∧
        replace ⟨file, false, some m⟩ tx path = (true, ⟨fresh, false, none⟩)) :
    let run := settle metadata size false replace file (some m) false image tx path
    if worth (length file) image then
      (replace ⟨file, false, some m⟩ tx path |>.1) = false ∧
        run = some (true, .ok (file, some m, length file)) ∨
      ∃ fresh, replace ⟨file, false, some m⟩ tx path = (true, ⟨fresh, false, none⟩) ∧
        length fresh = 0 ∧ run = some (true, .ok (fresh, none, 0))
    else run = some (false, .ok (file, some m, length file)) := by
  rw [prepared ok hp hi, measured]
  dsimp only
  split
  · rcases contract with fail | ⟨fresh, empty, success⟩
    · left
      simp [fail]
    · right
      exact ⟨fresh, success, empty, by simp [success]⟩
  · rfl

-- Both tests are inclusive. Saturation still leaves the excess test.
example : oversized 33554432 0 = some true := by decide
example : oversized 33554431 0 = some false := by decide
example : oversized (16 * 4000000) 4000000 = some true := by decide
example : oversized (16 * 4000000 - 1) 4000000 = some false := by decide
example : oversized top (top - 33554432) = some true := by decide
example : oversized top (top - 33554431) = some false := by decide
example : oversized (top - 1) (2^60) = some false := by decide
example : oversized top top = some false := by decide

private def probe (map : Option Nat) (reuse changed : Bool) :=
  settle (fun _ => Except.ok (ε := Unit) top) id false
    (fun opened (_ _ : Unit) =>
      if changed then (true, ⟨8, false, none⟩) else (false, opened))
    (7 : Nat) map reuse (2^60) () ()

example : probe (some 3) false true = some (true, .ok (8, none, 0)) := by rfl
example : probe (some 3) false false = some (true, .ok (7, some 3, top)) := by rfl
example : probe none false true = some (false, .ok (7, none, top)) := by rfl
example : probe (some 3) true true = some (false, .ok (7, some 3, top)) := by rfl

#print axioms subtraction_safe
#print axioms threshold
#print axioms max_prepared
#print axioms max_image
#print axioms metadata_error
#print axioms skipped
#print axioms ordinary_no_map
#print axioms prepared
#print axioms map_output_input

end DriverSettleExtract
