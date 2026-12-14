import RelrChecked

/-!
Compare two linked files without requiring identical virtual addresses,
table encodings or entry order. Pointers are compared relative to the
runtime address of an anchor symbol. A constant is observed verbatim.
-/
namespace Relr.Elf

open Mixed History

/-- For any target-width value, subtracting a relocated base from the
relocated value gives its original displacement, including wraparound. -/
theorem displacement (w : Nat) (hw : w = 4 ∨ w = 8) (x anchor bias : Nat) :
    ((x + bias) % modulus w + modulus w - (anchor + bias) % modulus w) % modulus w =
      (x + modulus w - anchor % modulus w) % modulus w := by
  unfold modulus
  rcases hw with rfl | rfl <;>
    simp only [show 256^4 = 4294967296 from rfl, show 256^8 = 18446744073709551616 from rfl] <;>
    omega

abbrev Observation := Nat × Nat

def signature (w anchor : Nat) (fs : List Field) : List Observation :=
  fs.map fun f =>
    if f.kind = .fixed then (0, f.addend)
    else (1, (f.addend + modulus w - anchor % modulus w) % modulus w)

/-- Reads both the actual multiplicity and actual final bytes. The
observer has no access to the intended addend or relocation kind. -/
def observe (b : ByteArray) (e : Parsed) (anchor bias : Nat) (ops : List Action)
    (positions : List Nat) : List Observation :=
  let mem := loaded b e bias ops
  positions.map fun p =>
    let n := visits ops p
    let v := peek e.width mem p
    (n, if n = 0 then v else
      (v + modulus e.width - (anchor + bias) % modulus e.width) % modulus e.width)

private theorem signature_ok (b : ByteArray) (e : Parsed) (hw : e.width = 4 ∨ e.width = 8)
    (anchor bias : Nat) (ops : List Action) (fs : List Field) (h : Result b e fs bias ops) :
    observe b e anchor bias ops (fs.map Field.site) = signature e.width anchor fs := by
  simp only [observe, signature, List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro f hf
  rw [h.values f hf, h.counts f hf]
  by_cases k : f.kind = .fixed
  · simp [intended, k]
  · simp [intended, k, displacement _ hw]

theorem observations (b : ByteArray) (e : Parsed) (fs : List Field) (present strict : Bool)
    (ok : certify b e fs present strict) (anchor bias : Nat) (ops : List Action)
    (perm : ops.Perm e.ops) :
    observe b e anchor bias ops (fs.map Field.site) = signature e.width anchor fs := by
  have r := sound b e fs present strict ok bias ops perm
  simp only [certify, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ok
  have h := signature_ok b e ok.1.1.1.1.1.1 anchor bias ops _ r
  have positions : (normalize e.width fs).map Field.site = fs.map Field.site := by
    simp only [normalize, List.map_map, Function.comp_def]
    apply List.map_congr_left
    intro f _
    split <;> rfl
  have same : signature e.width anchor (normalize e.width fs) = signature e.width anchor fs := by
    simp only [normalize, signature, List.map_map, Function.comp_def]
    apply List.map_congr_left
    intro f _
    cases k : f.kind <;> simp [k] <;> split <;> simp [k]
  rw [positions, same] at h
  exact h

/-- The same comparison applies to fresh and replaced images, to ELF
with and without RELR, and even to different layouts of the same source.
An inequality in the certificate is observable for *every* bias pair. -/
theorem equivalent {b c : ByteArray} {e d : Parsed} {fs gs : List Field} {p q s t : Bool}
    (left : certify b e fs p s) (right : certify c d gs q t)
    (a z bias₁ bias₂ : Nat) {xs ys : List Action} (hx : xs.Perm e.ops) (hy : ys.Perm d.ops) :
    observe b e a bias₁ xs (fs.map Field.site) = observe c d z bias₂ ys (gs.map Field.site) ↔
      signature e.width a fs = signature d.width z gs := by
  rw [observations _ _ _ _ _ left a bias₁ xs hx, observations _ _ _ _ _ right z bias₂ ys hy]


/-- The executable entry point. Only a successful parse and a successful
certificate can produce an observation vector. -/
def audit (b : ByteArray) (fs : List Field) (present strict : Bool) (anchor : Nat) :
    Except String (Parsed × List Observation) :=
  match parse b with
  | .error reason => .error reason
  | .ok e => if certify b e fs present strict
    then .ok (e, signature e.width anchor fs)
    else .error "certificate rejected"

/-- From acceptance of raw bytes alone, derive the predicted visits,
physical loader results, frame, and the reported normalized observations.
The whole mapped image is independent of the chosen schedule. -/
theorem audit_sound {b : ByteArray} {fs : List Field} {present strict : Bool}
    {anchor : Nat} {e : Parsed} {out : List Observation}
    (accepted : audit b fs present strict anchor = .ok (e, out)) :
    parse b = .ok e ∧ ∀ bias ops, ops.Perm e.ops →
      Result b e (normalize e.width fs) bias ops ∧
      loaded b e bias ops = loaded b e bias e.ops ∧
      observe b e anchor bias ops (fs.map Field.site) = out := by
  unfold audit at accepted
  cases h : parse b with
  | error why => rw [h] at accepted; contradiction
  | ok img =>
    simp only [h] at accepted
    split at accepted
    · rename_i ok
      cases accepted
      exact ⟨rfl, fun bias ops perm =>
        ⟨sound _ _ _ _ _ ok bias ops perm,
         byte_order_independent _ _ _ _ _ ok bias ops perm,
         observations _ _ _ _ _ ok _ bias ops perm⟩⟩
    · contradiction

end Relr.Elf
