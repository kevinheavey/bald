import ImportWrites
import PeLinkTablesImportProofs

/-! A loader that finds every part of an import table in memory reads back
the imports. -/
open Aeneas Aeneas.Std bald_pe_import ImportWrites
open PeBytes (raw)
open PeLink.Tables (leBytes ended writable)
open PeParts
namespace ImportRead

/-- What the loader calls an import. -/
def nameOf (i : ImportPlan) : PeLink.ImportName :=
  if i.by_ordinal then .ordinal i.hint.val else .named (spelled i.name.bytes.val) i.hint.val

def namesOf (d : DllPlan) : List PeLink.ImportName := d.imports.val.map nameOf

/-- One library's imports, with the slots where the program expects them. -/
def libraryOf (w iatRva : Nat) (d : DllPlan) : PeLink.Import :=
  ⟨spelled d.name.bytes.val,false,PeLink.Tables.slotsAt w (iatRva+d.iat_off.val) (namesOf d)⟩

/-- Every part is in memory, the address tables from `iatRva` on. -/
def Loaded (m : PeLink.Tables.Memory) (rva iatRva : Nat) (ps : List Part) : Prop :=
  ∀ p ∈ ps, m.Holds ((if p.iat then iatRva else rva)+p.off) p.bytes

private theorem zeros {w : Nat} (hw : w = 4 ∨ w = 8) : List.replicate w (0 : UInt8) = leBytes w 0 := by
  rcases hw with rfl | rfl <;> decide

/-- What a library's names and addresses have to be. An entry's top bit
marks an ordinal, so names are below 2 GiB. -/
structure Sane (rva iatRva : Nat) (d : DllPlan) : Prop where
  library : Clean d.name.bytes.val
  names : ∀ i ∈ d.imports.val, i.by_ordinal = false → Clean i.name.bytes.val ∧ rva+i.hint_name_off.val < 2^31
  table : 0 < rva
  slots : 0 < iatRva
  lookup_low : rva+d.ilt_off.val < 2^32
  name_low : rva+d.name_rva_off.val < 2^32
  slots_low : iatRva+d.iat_off.val < 2^32

private theorem sound {m : PeLink.Tables.Memory} {w rva iatRva : Nat} {d : DllPlan} (h : Loaded m rva iatRva (dllParts w rva iatRva d))
    (sane : Sane rva iatRva d) {k : Nat} {i : ImportPlan} (at_ : d.imports.val[k]? = some i) :
    PeLink.Tables.Sound m w (nameOf i,value w rva i) := by
  have mem : (i,k) ∈ d.imports.val.zipIdx := by rw [List.mem_zipIdx_iff_getElem?]; exact at_
  have part : ∀ p ∈ importParts w rva d (i,k), m.Holds ((if p.iat then iatRva else rva)+p.off) p.bytes := fun p hp =>
    h p (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,mem,hp⟩)))
  have hint : i.hint.val < 65536 := i.hint.hmax
  cases ord : i.by_ordinal with
  | true =>
    simp only [nameOf,value,ord,ite_true,PeLink.Tables.Sound]
    exact ⟨hint,trivial⟩
  | false =>
    have ⟨clean,low⟩ := sane.names i (List.mem_of_getElem? at_) ord
    have a := part ⟨false,i.hint_name_off.val,leBytes 2 i.hint.val,false⟩ (by simp [importParts,nameParts,ord])
    have b := part ⟨false,i.hint_name_off.val+2,raw i.name.bytes.val,false⟩ (by simp [importParts,nameParts,ord])
    have c := part ⟨false,i.hint_name_off.val+2+i.name.bytes.val.length,[0],true⟩ (by simp [importParts,nameParts,ord])
    simp only [Bool.false_eq_true,ite_false] at a b c
    simp only [nameOf,value,ord,Bool.false_eq_true,ite_false,PeLink.Tables.Sound]
    refine ⟨by have := sane.table; omega,low,PeLink.Tables.Memory.number_leBytes a (by simpa using hint),?_⟩
    refine PeLink.Tables.Memory.text_ended (writable_spelled clean) ?_
    rw [ended_spelled,PeLink.Tables.Memory.holds_append,PeBytes.raw_length]
    exact ⟨by rw [show rva+i.hint_name_off.val+2 = rva+(i.hint_name_off.val+2) by omega]; exact b,
      by rw [show rva+i.hint_name_off.val+2+i.name.bytes.val.length =
        rva+(i.hint_name_off.val+2+i.name.bytes.val.length) by omega]; exact c⟩

/-- A table of names at `a`, whose entries and end are in memory. -/
private theorem names_read {m : PeLink.Tables.Memory} {w rva iatRva a : Nat} {d : DllPlan} (hw : w = 4 ∨ w = 8)
    (h : Loaded m rva iatRva (dllParts w rva iatRva d)) (sane : Sane rva iatRva d)
    (entry : ∀ k i, d.imports.val[k]? = some i → m.Holds (a+k*w) (leBytes w (value w rva i)))
    (stop : m.Holds (a+d.imports.val.length*w) (List.replicate w 0)) :
    m.list (m.importName w) w a = .ok (namesOf d) := by
  have len : (namesOf d).length = d.imports.val.length := by simp [namesOf]
  have fits := PeLink.Tables.Memory.holds_fits stop (by rcases hw with rfl | rfl <;> simp)
  have : d.imports.val.length ≤ d.imports.val.length*w := Nat.le_mul_of_pos_right _ (by omega)
  rw [List.length_replicate] at fits
  refine PeLink.Tables.Memory.list_ok (by rw [len]; omega) ?_ ?_
  · intro k hk
    have hk' : k < d.imports.val.length := by rw [← len]; exact hk
    have at_ := List.getElem?_eq_getElem hk'
    have := PeLink.Tables.read_name (a := a+w*k) hw (sound h sane at_) (by
      have := entry k _ at_; rw [Nat.mul_comm] at this; exact this)
    rw [this]; simp [namesOf]
  · rw [len,Nat.mul_comm w]
    rw [zeros hw] at stop
    simp [PeLink.Tables.Memory.importName,PeLink.Tables.Memory.number_leBytes stop (Nat.pow_pos (by decide)),
      Bind.bind,Except.bind,Pure.pure,Except.pure]

/-- The loader reads one library's row, and finds the same names in the
slots, for loaders that ignore the lookup table. -/
theorem row_read {m : PeLink.Tables.Memory} {w rva iatRva : Nat} {d : DllPlan} (hw : w = 4 ∨ w = 8)
    (h : Loaded m rva iatRva (dllParts w rva iatRva d)) (sane : Sane rva iatRva d) :
    m.importRow w (rva+d.descriptor_off.val) = .ok (some (libraryOf w iatRva d)) ∧
      m.list (m.importName w) w (iatRva+d.iat_off.val) = .ok (namesOf d) := by
  have each (p) (hp : p ∈ dllParts w rva iatRva d) := h p hp
  have entry (k i) (at_ : d.imports.val[k]? = some i) (p) (hp : p ∈ entryParts w rva d k i) :=
    h p (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨(i,k),by rw [List.mem_zipIdx_iff_getElem?]; exact at_,List.mem_append_left _ hp⟩)))
  have lookups : m.list (m.importName w) w (rva+d.ilt_off.val) = .ok (namesOf d) := by
    refine names_read hw h sane (fun k i at_ => ?_) ?_
    · have := entry k i at_ ⟨false,d.ilt_off.val+k*w,leBytes w (value w rva i),false⟩ (by simp [entryParts])
      simpa [Nat.add_assoc] using this
    · have := each ⟨false,d.ilt_off.val+d.imports.val.length*w,List.replicate w 0,true⟩ (by simp [dllParts,endParts])
      simpa [Nat.add_assoc] using this
  have slots : m.list (m.importName w) w (iatRva+d.iat_off.val) = .ok (namesOf d) := by
    refine names_read hw h sane (fun k i at_ => ?_) ?_
    · have := entry k i at_ ⟨true,d.iat_off.val+k*w,leBytes w (value w rva i),false⟩ (by simp [entryParts])
      simpa [Nat.add_assoc] using this
    · have := each ⟨true,d.iat_off.val+d.imports.val.length*w,List.replicate w 0,true⟩ (by simp [dllParts,endParts])
      simpa [Nat.add_assoc] using this
  refine ⟨?_,slots⟩
  have a := each ⟨false,d.descriptor_off.val,leBytes 4 (rva+d.ilt_off.val),false⟩ (by simp [dllParts,rowParts])
  have b := each ⟨false,d.descriptor_off.val+12,leBytes 4 (rva+d.name_rva_off.val),false⟩ (by simp [dllParts,rowParts])
  have c := each ⟨false,d.descriptor_off.val+16,leBytes 4 (iatRva+d.iat_off.val),false⟩ (by simp [dllParts,rowParts])
  have n := each ⟨false,d.name_rva_off.val,raw d.name.bytes.val,false⟩ (by simp [dllParts,endParts])
  have z := each ⟨false,d.name_rva_off.val+d.name.bytes.val.length,[0],true⟩ (by simp [dllParts,endParts])
  simp only [Bool.false_eq_true,ite_false,← Nat.add_assoc] at a b c n z
  have library : m.text (rva+d.name_rva_off.val) = .ok (spelled d.name.bytes.val) := by
    refine PeLink.Tables.Memory.text_ended (writable_spelled sane.library) ?_
    rw [ended_spelled,PeLink.Tables.Memory.holds_append,PeBytes.raw_length]
    exact ⟨n,z⟩
  have e0 := PeLink.Tables.Memory.number_leBytes a (by have := sane.lookup_low; simpa using this)
  have e1 := PeLink.Tables.Memory.number_leBytes b (by have := sane.name_low; simpa using this)
  have e2 := PeLink.Tables.Memory.number_leBytes c (by have := sane.slots_low; simpa using this)
  have r0 := sane.table
  have r1 := sane.slots
  simp [PeLink.Tables.Memory.importRow,e0,e1,e2,library,lookups,libraryOf,show rva ≠ 0 by omega,show iatRva ≠ 0 by omega,
    Bind.bind,Except.bind,Pure.pure,Except.pure]

/-- The empty row that ends the directory. -/
theorem null_read {m : PeLink.Tables.Memory} {w a : Nat} (h : m.Holds a (List.replicate 20 0)) :
    m.importRow w a = .ok none := by
  have split : List.replicate 20 (0 : UInt8) = leBytes 4 0 ++ leBytes 8 0 ++ leBytes 4 0 ++ leBytes 4 0 := by decide
  simp only [split,PeLink.Tables.Memory.holds_append,List.length_append,PeLink.Tables.leBytes_length] at h
  have e0 := PeLink.Tables.Memory.number_leBytes h.1.1.1 (by decide)
  have e1 := PeLink.Tables.Memory.number_leBytes h.1.2 (by decide)
  have e2 := PeLink.Tables.Memory.number_leBytes h.2 (by decide)
  simp [PeLink.Tables.Memory.importRow,e0,e1,e2,Bind.bind,Except.bind,Pure.pure,Except.pure]

end ImportRead
