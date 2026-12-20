import RelrObjects

/-!
Recover the entire field witness from object bytes and linked bytes.
This path performs one static read and one dynamic read. The
correspondence with the old witness checker holds in both directions.
-/
namespace Relr.Elf.Raw

open Mixed Objects

structure View where
  image : Parsed
  fields : List Field
  anchor : Nat
  out : List Observation

def inspect (b : ByteArray) (inputs : List ByteArray) (strict : Bool) : Except String View :=
  match parse b with
  | .error reason => .error reason
  | .ok e =>
    match resolve e.width b inputs with
    | .error reason => .error reason
    | .ok (origin, source) =>
      let fs := source.map (Slot.request e.width e.relr.isSome)
      if certify b e (physical fs) e.relr.isSome strict then
        .ok ⟨e, fs, origin, signature e.width origin fs⟩
      else .error "certificate rejected"

variable {b : ByteArray} {inputs : List ByteArray} {strict : Bool} {v : View}

theorem audited (ok : inspect b inputs strict = .ok v) :
    auditObjects b inputs v.fields v.image.relr.isSome strict v.anchor = .ok (v.image, v.out) := by
  unfold inspect at ok
  cases h : parse b with
  | error _ => rw [h] at ok; contradiction
  | ok e =>
    simp only [h] at ok
    cases a : resolve e.width b inputs with
    | error _ => rw [a] at ok; contradiction
    | ok pair =>
      obtain ⟨anchor, source⟩ := pair
      simp only [a] at ok
      split at ok
      · rename_i accepted
        cases ok
        simp [auditObjects, auditSource, audit, h, accepted, a]
      · contradiction

/-- Any field list, packing convention and origin that could previously
pass the audit will be recovered exactly. -/
theorem complete {fs : List Field} {present : Bool} {anchor : Nat} {e : Parsed}
    {out : List Observation} (ok : auditObjects b inputs fs present strict anchor = .ok (e, out)) :
    e.relr.isSome = present ∧ inspect b inputs strict = .ok ⟨e, fs, anchor, out⟩ := by
  obtain ⟨linked, source, resolved, fields, _⟩ := object_sound ok
  have h := (source_sound linked).1
  simp only [auditSource, audit, h] at linked
  by_cases accepted : certify b e (physical fs) present strict
  · rw [ite_eq_left accepted] at linked
    cases linked
    have tag : e.relr.isSome = present := by
      have checks := accepted
      simp only [certify, Bool.and_eq_true, beq_iff_eq] at checks
      exact checks.1.1.1.1.2
    refine ⟨tag, ?_⟩
    simp only [inspect, h, resolved, tag, fields, ite_eq_left accepted]
  · rw [ite_eq_right accepted] at linked
    contradiction

def prediction (inputs : List ByteArray) : Except String (List Observation) :=
  let w := inputWidth inputs
  match plan w inputs with
  | .ok p => .ok (p.recipes.map (Recipe.sample w))
  | .error reason => .error reason

/-- The result is determined before linking, even though the execution
reconstructed the observation sites from the output symbol table. -/
theorem predict (ok : inspect b inputs strict = .ok v) :
    prediction inputs = .ok v.out := by
  obtain ⟨p,hp,h⟩ := object_prediction (audited ok)
  simp only [prediction, hp, h]

def observations (b : ByteArray) (v : View) (bias : Nat) (ops : List Action) :=
  observe b v.image v.anchor bias ops (v.fields.map Field.site)

structure Valid (b : ByteArray) (inputs : List ByteArray) (v : View) : Prop where
  parsed : parse b = .ok v.image
  predicted : prediction inputs = .ok v.out
  loadedAt : ∀ bias ops, ops.Perm v.image.ops →
    observations b v bias ops = v.out ∧ loaded b v.image bias ops = loaded b v.image bias v.image.ops
  slots : ∃ source, resolve v.image.width b inputs = .ok (v.anchor, source) ∧
    source.map (Slot.request v.image.width v.image.relr.isSome) = v.fields ∧
    ∀ bias ops, ops.Perm v.image.ops → ∀ s ∈ source,
      peek v.image.width (loaded b v.image bias ops) s.site = s.runtime v.image.width bias ∧
      visits ops s.site = if s.symbol.isSome then 1 else 0

theorem valid (ok : inspect b inputs strict = .ok v) : Valid b inputs v := by
  obtain ⟨linked, slots⟩ := object_sound (audited ok)
  obtain ⟨parsed, cert⟩ := source_sound linked
  refine ⟨parsed, predict ok, ?_, slots⟩
  intro bias ops perm
  exact (cert bias ops perm).2.symm

/-- Across different revisions, equality of the complete observations is
equivalent to equality of the object-only predictions. -/
theorem compare {c : ByteArray} {other : List ByteArray} {u : View}
    (one : Valid b inputs v) (two : Valid c other u)
    (bias₁ bias₂ : Nat) {xs ys : List Action} (hx : xs.Perm v.image.ops) (hy : ys.Perm u.image.ops) :
    observations b v bias₁ xs = observations c u bias₂ ys ↔ prediction inputs = prediction other := by
  rw [(one.loadedAt _ _ hx).1, (two.loadedAt _ _ hy).1, one.predicted, two.predicted]
  simp

end Relr.Elf.Raw
