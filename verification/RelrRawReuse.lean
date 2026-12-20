import RelrRawTrace

/-!
An old file can sometimes serve a new input revision. Under unchanged
placement, the object-only prediction tells us exactly when that is true
for the audited fields. In particular it detects a stale publication even
when two references happen to share the same physical packing policy.
-/
namespace Relr.Elf.Raw

open Mixed History Objects

private theorem address (w : Nat) (present : Bool) (source : List Slot) :
    (source.map (Slot.request w present)).map Field.site = source.map Slot.site := by
  simp only [List.map_map]
  apply List.map_congr_left
  intro s _
  cases s with | mk site symbol addend =>
  cases symbol <;> rfl

/-- A successful static placement is enough for this identity. There
is no premise about the file's data bytes or dynamic tables. -/
theorem placed {w anchor : Nat} {b : ByteArray} {inputs : List ByteArray}
    {source : List Slot} (ok : resolve w b inputs = .ok (anchor, source))
    (present : Bool) :
    prediction inputs = .ok (signature w anchor (source.map (Slot.request w present))) := by
  unfold resolve at ok
  split at ok
  · contradiction
  · rename_i h
    have width : w = inputWidth inputs := by simpa using h
    subst w
    cases hp : plan (inputWidth inputs) inputs with
    | error _ => rw [hp] at ok; contradiction
    | ok p =>
      simp only [hp] at ok
      split at ok
      · contradiction
      · rename_i origin base heq
        cases ok
        have hw : inputWidth inputs = 4 ∨ inputWidth inputs = 8 := by
          unfold inputWidth
          split <;> simp
        simp only [prediction, hp, Except.ok.injEq]
        exact (place_signature _ hw anchor base present p.recipes).symm

private theorem slot_injective {w anchor : Nat} (hw : w = 4 ∨ w = 8)
    (present : Bool) {a b : Slot} (pos : a.site = b.site)
    (signatureEq : signature w anchor [a.request w present] =
      signature w anchor [b.request w present]) :
    a.request w present = b.request w present := by
  cases a with | mk i x m =>
  cases b with | mk j y n =>
  change i = j at pos
  subst j
  cases x <;> cases y <;> simp only [Slot.request] at signatureEq ⊢
  · simp [signature] at signatureEq
    rw [signatureEq]
  · split at signatureEq <;> simp [signature] at signatureEq
  · split at signatureEq <;> simp [signature] at signatureEq
  · have same := signatureEq
    split at same <;> simp [signature] at same
    all_goals
      congr 1
      unfold modulus at *
      rcases hw with rfl | rfl <;>
        simp only [show 256^4 = 4294967296 from rfl, show 256^8 = 18446744073709551616 from rfl] at * <;>
        omega

private theorem fields_injective {w anchor : Nat} (hw : w = 4 ∨ w = 8)
    (present : Bool) {left right : List Slot} (pos : left.map Slot.site = right.map Slot.site)
    (sig : signature w anchor (left.map (Slot.request w present)) =
      signature w anchor (right.map (Slot.request w present))) :
    left.map (Slot.request w present) = right.map (Slot.request w present) := by
  induction left generalizing right with
  | nil =>
    cases right <;> simp_all
  | cons a left ih =>
    cases right with
    | nil => simp at pos
    | cons b right =>
      simp only [List.map_cons, List.cons.injEq] at pos ⊢
      simp only [signature, List.map_cons, List.cons.injEq] at sig
      refine ⟨slot_injective (anchor := anchor) hw present pos.1 ?_,ih pos.2 sig.2⟩
      simpa only [signature, List.map_cons, List.map_nil, List.cons.injEq, and_true] using sig.1

variable {b : ByteArray} {before after : List ByteArray} {v : View}
    {strict : Bool} {source : List Slot}

/-- Reusing the old file returns the identical view for a new revision
with the same prediction, if the target spacing and slot placements can
be recovered from that file. -/
theorem reuse (old : inspect b before strict = .ok v)
    (resolveNew : resolve v.image.width b after = .ok (v.anchor, source))
    (sites : source.map Slot.site = v.fields.map Field.site)
    (same : prediction before = prediction after) :
    inspect b after strict = .ok v := by
  obtain ⟨oldSlots, resolveOld, req, _⟩ := (valid old).slots
  have width : v.image.width = 4 ∨ v.image.width = 8 := by
    unfold resolve at resolveOld
    split at resolveOld
    · contradiction
    · rename_i h
      have width : v.image.width = inputWidth before := by simpa using h
      rw [width]
      unfold inputWidth
      split <;> simp
  have eq : source.map Slot.site = oldSlots.map Slot.site := by
    rw [sites, ← req, address]
  rw [placed resolveOld v.image.relr.isSome, placed resolveNew v.image.relr.isSome,
    Except.ok.injEq] at same
  have fields := fields_injective width v.image.relr.isSome eq same.symm
  have parsed := (valid old).parsed
  simp only [inspect, parsed, resolveNew, fields]
  simpa only [inspect, parsed, resolveOld] using old

/-- Even if the new inspection is allowed to omit the strict encoding
check, changed source observations cannot reuse stale bytes. -/
theorem unchanged {t : Bool} {u : View} (old : inspect b before strict = .ok v)
    (resolveNew : resolve v.image.width b after = .ok (v.anchor, source))
    (sites : source.map Slot.site = v.fields.map Field.site)
    (next : inspect b after t = .ok u) : prediction before = prediction after := by
  have first := valid old
  have second := valid next
  have image : v.image = u.image := Except.ok.inj (first.parsed.symm.trans second.parsed)
  obtain ⟨newSlots, resolved, req, _⟩ := second.slots
  rw [image, resolved, Except.ok.injEq, Prod.mk.injEq] at resolveNew
  have pos : v.fields.map Field.site = u.fields.map Field.site := by
    rw [← req, address, resolveNew.2, sites]
  apply (compare first second 0 0 (.refl _) (.refl _)).mp
  unfold observations
  rw [image, pos, resolveNew.1]

theorem reuse_iff (old : inspect b before strict = .ok v)
    (resolveNew : resolve v.image.width b after = .ok (v.anchor, source))
    (sites : source.map Slot.site = v.fields.map Field.site) :
    (∃ u, inspect b after strict = .ok u) ↔ prediction before = prediction after :=
  ⟨fun ⟨_, ok⟩ => unchanged old resolveNew sites ok,
    fun equal => ⟨v,reuse old resolveNew sites equal⟩⟩


/-- Given an audited view of a file, read only symbol placement and
new object data. Outside the fixed-placement case, return an error.
Within it, decide whether the new revision requires a new publication
for the audited fields. It never looks up a site through the load map. -/
def reusable (b : ByteArray) (v : View) (inputs : List ByteArray) : Except String Bool :=
  match resolve v.image.width b inputs with
  | .error reason => .error reason
  | .ok (origin, slots) =>
    if origin = v.anchor ∧ slots.map Slot.site = v.fields.map Field.site then
      let fs := slots.map (Slot.request v.image.width v.image.relr.isSome)
      .ok (signature v.image.width origin fs == v.out)
    else .error "changed source placement"

/-- The shortcut returns a Boolean exactly for static inputs that resolve
in the old file to the original observation sites and anchor. -/
theorem reuse_domain :
    (∃ answer, reusable b v after = .ok answer) ↔
      ∃ slots, resolve v.image.width b after = .ok (v.anchor, slots) ∧
        slots.map Slot.site = v.fields.map Field.site := by
  unfold reusable
  cases hr : resolve v.image.width b after with
  | error _ => simp
  | ok pair =>
    obtain ⟨origin,slots⟩ := pair
    simp only [Except.ok.injEq, Prod.mk.injEq]
    by_cases h : origin = v.anchor ∧ slots.map Slot.site = v.fields.map Field.site
    · rw [ite_eq_left h]
      exact ⟨fun _ => ⟨slots, ⟨h.1,rfl⟩,h.2⟩, fun _ => ⟨_,rfl⟩⟩
    · rw [ite_eq_right h]
      constructor
      · rintro ⟨_,he⟩; contradiction
      · rintro ⟨_,⟨eq,rfl⟩,pos⟩
        exact (h ⟨eq,pos⟩).elim

theorem reusable_exact {answer : Bool} (old : inspect b before strict = .ok v)
    (check : reusable b v after = .ok answer) :
    (answer = true ↔ prediction before = prediction after) ∧
    (answer = true → inspect b after strict = .ok v) ∧
    (answer = false → ∀ t, ∃ reason, inspect b after t = .error reason) := by
  unfold reusable at check
  cases hr : resolve v.image.width b after with
  | error _ => rw [hr] at check; contradiction
  | ok pair =>
    obtain ⟨origin, slots⟩ := pair
    simp only [hr] at check
    split at check
    · rename_i h
      obtain ⟨rfl, sites⟩ := h
      cases check
      have eq : (signature v.image.width v.anchor
          (slots.map (Slot.request v.image.width v.image.relr.isSome)) == v.out) = true ↔
          prediction before = prediction after := by
        rw [predict old, placed hr v.image.relr.isSome, Except.ok.injEq, beq_iff_eq, eq_comm]
      refine ⟨eq, fun yes => reuse old hr sites (eq.mp yes), ?_⟩
      intro changed t
      cases hx : inspect b after t with
      | error why => exact ⟨why,rfl⟩
      | ok u =>
        have yes := eq.mpr (unchanged old hr sites hx)
        rw [changed] at yes
        contradiction
    · contradiction

end Relr.Elf.Raw
