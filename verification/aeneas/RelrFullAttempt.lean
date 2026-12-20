import RelrEndian
import RelrPublished

/-! Compare the result of a full placement with the independent observation
of the supplied sites. Keep the updated byte hint even on a retry. -/
open Aeneas Aeneas.Std Result bald_elf_relr
namespace Relr.Extracted.Attempts
open Published

abbrev Output := Option Physical × Std.U64
abbrev Plan := Option Reference × Nat

structure Checks (size : WordSize) (big : Bool) (q : Nat) (out : Output) (plan : Plan) : Prop where
  hint : out.2.val = plan.2
  decision : out.1.isSome = plan.1.isSome
  commit : ∀ i r, out.1 = some i → plan.1 = some r → Agrees (wordBytes size).val big q i r

theorem declined (size : WordSize) (big : Bool) (q : Nat)
    (hint : Std.U64) (n : Nat) (h : hint.val = n) :
    Checks size big q (none, hint) (none, n) :=
  ⟨h, rfl, fun _ _ impossible => by contradiction⟩

theorem committed (size : WordSize) (big : Bool) (q : Nat)
    (hint : Std.U64) (n : Nat) (h : hint.val = n) (i : Physical) (r : Reference)
    (agree : Agrees (wordBytes size).val big q i r) :
    Checks size big q (some i, hint) (some r, n) := by
  refine ⟨h, rfl, ?_⟩
  intro old new a b
  cases a
  cases b
  exact agree

def place (size : WordSize) (big : Bool) (hint : Std.U64) (file : Slice Std.U8)
    (p : Placement) (value : Std.U64) : Result Output := do
  let pass ← attempt size hint file p
  if pass.1 = .published then
    let table ← outputFields (fieldBytes size) big (sectionData pass.2.1 p)
    ok (some ⟨table.val.map UScalar.val, value.val⟩, pass.2.2)
  else
    ok (none, pass.2.2)

def reservation (size : WordSize) (p : Placement) :=
  max p.bytes.val ((canonicalWords size p).length * (wordBytes size).val)

def fits (size : WordSize) (len : Nat) (p : Placement) :=
  let w := (wordBytes size).val
  p.otherFit && (canonicalWords size p).length ≤ p.bytes.val / w &&
    p.bytes.val % w == 0 && p.offset.val + p.bytes.val ≤ len

def planFull (size : WordSize) (q : Nat) (file : Slice Std.U8) (p : Placement)
    (value : Std.U64) : Plan :=
  (if fits size file.val.length p then
     some (full q (p.sites.val.map UScalar.val) value.val)
   else none, reservation size p)

private theorem ready (size : WordSize) (file : Slice Std.U8) (p : Placement) :
    (predictPass size (file.val.map UScalar.val) p).1 = .published ↔ fits size file.val.length p := by
  have pos : 0 < (wordBytes size).val := by cases size <;> decide
  simp only [fits, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, predictPass,
    List.length_map, Nat.le_div_iff_mul_le pos]
  split <;> [split; skip] <;> grind

/-- This includes an empty table, spare slots, an unrelated section
that still needs another layout pass, and rejection by the file writer. -/
theorem fullAttempt (size : WordSize) (big : Bool) (q : Nat) (hint : Std.U64)
    (file : Slice Std.U8) (p : Placement) (value : Std.U64)
    (valid : Valid size p) (fit : ∀ x ∈ p.sites.val, x.val < 256 ^ (wordBytes size).val) :
    place size big hint file p value ⦃ r => Checks size big q r (planFull size q file p value) ⦄ := by
  unfold place
  apply WP.spec_bind (WP.spec_and (passHint size hint file p valid)
    (stream size big hint file p valid fit))
  rintro ⟨status, bytes, next⟩ ⟨⟨result, amount⟩, read⟩
  have gate : status = .published ↔ fits size file.val.length p := by
    rw [← ready, ← result]
  by_cases done : status = .published
  · simp only [done, ite_true, planFull, gate.mp done]
    apply WP.spec_bind (read done)
    intro table out
    apply (WP.spec_ok _).mpr
    apply committed _ _ _ _ _ amount
    apply placed
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact ⟨valid.1 y hy, fit y hy⟩
    · rw [out.1]
      exact readPadding size p big valid fit
  · simp only [done, ite_false, planFull, mt gate.mpr done, Bool.false_eq_true]
    apply (WP.spec_ok _).mpr
    exact declined _ _ _ _ _ amount

#print axioms fullAttempt
end Relr.Extracted.Attempts
