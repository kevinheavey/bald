import DriverPositiveExampleControls

/-! A width test alone loses legitimate same-section references. Decide
the actual exception after edits to the selected relocation rows. -/
namespace LinkReference.Equivalence.DriverAuditExcused
open SystemLink SystemLink.Meaning DriverPositiveExample

def sensitive (a : Atom) (v : Value) : Place → Bool
  | .inside i j _ => !(i == a.file && j == a.data.index)
  | .missing | .absolute _ => decide (v ≠ .address)
  | .layout _ | .shared .. => true

theorem sensitive_iff (a : Atom) (v : Value) (t : Place) :
    sensitive a v t = true ↔
      (∀ off, t ≠ .inside a.file a.data.index off) ∧
      (v = .address → t ≠ .missing ∧ ∀ n, t ≠ .absolute n) := by
  cases t <;> simp [sensitive] <;> grind

def narrow (p : Selection) : Bool :=
  p.atoms.toList.any fun a => a.data.relocs.toList.any fun r =>
    (p.options.machine.rule r.code).any fun rule =>
      0 < rule.width && rule.width < 4 &&
      sensitive a rule.value (p.link.place (p.link.key a.file r.symbol))

theorem narrow_sound {p : Selection} (hit : narrow p = true) : Excused p := by
  simp only [narrow,List.any_eq_true,Option.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    sensitive_iff] at hit
  obtain ⟨a,ma,r,mr,rule,h,⟨pos,lt⟩,apart,addr⟩ := hit
  exact .narrow (a := a) (r := r) (by simpa using ma) (by simpa using mr) h pos lt apart addr

def editAtom (f : Reloc → Reloc) (a : Atom) : Atom :=
  {a with data := {a.data with relocs := a.data.relocs.map f}}

def edit (p : Selection) (f : Reloc → Reloc) : Selection :=
  {p with atoms := p.atoms.map (editAtom f)}

/-- For an unexcused baseline without merging or a frame index, changing
the rows preserves every size, count and source-side check. The only new
excuse is exactly the computed short-field test. -/
theorem edit_iff {p : Selection} (baseline : ¬ Excused p)
    (plain : p.atoms.toList.all (fun a => !Case.mergeable a.data) = true)
    (frames : p.options.frameHeader = false) (f : Reloc → Reloc) :
    Excused (edit p f) ↔ narrow (edit p f) = true := by
  refine ⟨?_,narrow_sound⟩
  have noMerge {a} (m : a ∈ (edit p f).atoms) : Case.mergeable a.data ≠ true := by
    obtain ⟨b,mb,rfl⟩ := Array.mem_map.mp m
    have h := List.all_eq_true.mp plain b (by simpa using mb)
    simpa [editAtom,Case.mergeable] using h
  intro bad
  cases bad with
  | damaged m ne h => exact False.elim (baseline (.damaged m ne h))
  | stray m read h => exact False.elim (baseline (.stray m read h))
  | copies h => exact False.elim (baseline (.copies h))
  | twice h => exact False.elim (Bool.false_ne_true (frames.symm.trans h))
  | mergeable _ m h => exact False.elim (noMerge m h)
  | outside _ _ m h => exact False.elim (noMerge m h)
  | large h =>
    apply False.elim ∘ baseline
    apply Excused.large
    simp only [edit,Array.toList_map,List.map_map,Function.comp_def] at h
    exact h
  | many h =>
    apply False.elim ∘ baseline
    apply Excused.many
    simpa [edit,editAtom,Function.comp_def] using h
  | @narrow a r rule ma mr h pos lt apart addr =>
    simp only [narrow,List.any_eq_true,Option.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,
      sensitive_iff]
    exact ⟨a,by simpa using ma,r,by simpa using mr,rule,h,⟨pos,lt⟩,apart,addr⟩

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000

/-- Mutations of the selected row only. The original object bytes stay
fixed, so these controls do not assert a second ELF parse or link. -/
noncomputable def field (code sym : Nat) :=
  edit PC.program fun r => {r with code := code, symbol := sym}

theorem field_iff (code sym : Nat) : Excused (field code sym) ↔ narrow (field code sym) = true :=
  edit_iff PC.unexcused (by rw [PC.program_is]; decide_cbv) (by kernel_rfl) _

/-- The actual field crosses files. Changing PC32 to PC16 triggers the
exception. Keeping PC16 and targeting _start in the same section clears it. -/
theorem boundary :
    field 2 2 = PC.program ∧
    PC.program.link.place (PC.program.link.key 0 1) = .inside 0 1 0 ∧
    Excused (field 13 2) ∧ ¬ Excused (field 13 1) ∧
    DriverPositiveExample.fullWidth (field 13 1) = false := by
  rw [field_iff,field_iff]
  unfold field
  rw [PC.program_is]
  exact ⟨by kernel_rfl,by kernel_rfl,by decide_cbv,by decide_cbv,by decide_cbv⟩

#print axioms sensitive_iff
#print axioms narrow_sound
#print axioms edit_iff
#print axioms field_iff
#print axioms boundary
end LinkReference.Equivalence.DriverAuditExcused
