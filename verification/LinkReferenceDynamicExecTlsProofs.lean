import LinkReferenceDynamicLibcTlsProofs

/-! Thread-relative offsets shared by multiple regular objects. -/
namespace LinkReference.Dynamic
open Relr.Elf Relr.Dynamic Relr.Dynamic.PltX86 LinkLayout

namespace ExecTls
variable {us : List Use} {r s : Indirect}

theorem present (h : Use.indirect r ∈ us) : r ∈ indirect us :=
  List.mem_filterMap.mpr ⟨_,h,rfl⟩

theorem hasSlot (h : Use.indirect r ∈ us) : r.anchor ∈ slots us :=
  List.mem_eraseDups.mpr (List.mem_map_of_mem (present h))

theorem sharing (m : Map) (hr : Use.indirect r ∈ us) (hs : Use.indirect s ∈ us) :
    slot us m r.anchor = slot us m s.anchor ↔ r.anchor = s.anchor := by
  unfold slot
  have a := List.idxOf_lt_length_iff.mpr (hasSlot hr)
  have d := List.idxOf_lt_length_iff.mpr (hasSlot hs)
  constructor
  · intro same
    have idx : (slots us).idxOf r.anchor = (slots us).idxOf s.anchor := by omega
    have atR := (List.getElem?_eq_some_iff.mpr ⟨a,List.getElem_idxOf a⟩)
    rw [idx,List.getElem?_eq_getElem d,List.getElem_idxOf d] at atR
    exact (Option.some.inj atR).symm
  · intro same; rw [same]

/-- The executable TLS templates use signed displacements and wide words.
Every field has a unique extension independent of the expected target. -/
theorem decode_field {m tp f} (h : f ∈ fields us m tp) (raw : Nat) :
    f.kind.form.decode (f.kind.form.negative f.expression) raw = f.kind.form.extend raw := by
  rcases List.mem_append.mp h with use | slot
  · obtain ⟨u,_,rfl⟩ := List.mem_map.mp use
    cases u with
    | direct r => cases w : r.wide <;> simp [Use.field,Direct.field,w,Kind.form]
    | indirect r => simp [Use.field,Indirect.field,Kind.form]
    | moduleDescriptor | moduleBase => simp [Use.field,Kind.form]
  · obtain ⟨a,_,rfl⟩ := List.mem_map.mp slot
    simp [slotField,Kind.form]

end ExecTls

end LinkReference.Dynamic
