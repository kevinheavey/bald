import DelayWrites
import PeLinkTablesImportProofs

/-! A loader and the delay load helper read back the delay imports that Bald
writes, and find the thunks and resolvers. -/
open Aeneas Aeneas.Std Result bald_pe_delay_import
open PeBytes (raw)
open PeStore (part store)
open PeLink.Tables (leBytes ended writable Memory)
open PeParts DelayStore DelayCode DelayWrites
namespace DelayRead
set_option linter.unusedSimpArgs false

def reference : Machine → PeLink.Machine | .I386 => .i386 | .Amd64 => .x64 | .Arm64 => .arm64

theorem same_width (machine : Machine) : (reference machine).width = width machine := by cases machine <;> rfl

theorem widths (machine : Machine) : width machine = 4 ∨ width machine = 8 := by cases machine <;> simp [width]

/-! What is read. Names carry hint zero, as from LLD. -/

def nameOf (i : Import) : PeLink.ImportName :=
  if i.by_ordinal then .ordinal i.hint.val else .named (spelled i.name.bytes.val) 0

def namesOf (d : Dll) : List PeLink.ImportName := d.imports.val.map nameOf

/-- Where each slot points at first. -/
def stubsOf (places : write.Places) (d : Dll) : List Nat := d.imports.val.map fun i => places.text.val+i.thunk.val

def libraryOf (machine : Machine) (places : write.Places) (d : Dll) : PeLink.Tables.DelayImport :=
  ⟨⟨spelled d.name.bytes.val,true,PeLink.Tables.slotsAt (width machine) (places.writable.val+d.iat.val) (namesOf d)⟩,
    places.writable.val+d.module.val,stubsOf places d⟩

/-! The zeros that the writers leave alone. -/

def zeros (k n : Nat) : Part := ⟨false,k,List.replicate n 0,true⟩

/-- The hint and the end of an import's name. -/
def blankName (i : Import) : List Part :=
  if i.by_ordinal then [] else [zeros i.hint_name_off.val 2,zeros (i.hint_name_off.val+2+i.name.bytes.val.length) 1]

/-- The end of a library's name and of its lookup table. -/
def blankLibrary (machine : Machine) (d : Dll) : List Part :=
  [zeros (d.name_off.val+d.name.bytes.val.length) 1,zeros (d.int.val+d.imports.val.length*width machine) (width machine)] ++
    d.imports.val.flatMap blankName

def blank (machine : Machine) (dlls : List Dll) : List Part :=
  zeros (32*dlls.length) 32 :: dlls.flatMap (blankLibrary machine)

/-- What a library's names and addresses have to be. An entry's top bit
marks an ordinal, so names are below 2 GiB. -/
structure Sane (places : write.Places) (d : Dll) : Prop where
  table : 0 < places.data.val
  library : Clean d.name.bytes.val
  names : ∀ i ∈ d.imports.val, i.by_ordinal = false → Clean i.name.bytes.val ∧ places.data.val+i.hint_name_off.val < 2^31

def Loaded (m : Memory) (rva : Nat) (ps : List Part) : Prop := ∀ p ∈ ps, m.Holds (rva+p.off) p.bytes

theorem rows_at {α : Type} {read : Nat → CoreLink.Result α} {w : Nat} : ∀ {a : Nat} (xs : List α),
    (∀ k x, xs[k]? = some x → read (a+w*k) = .ok x) → Memory.rows read w a xs.length = .ok xs
  | a,[],_ => rfl
  | a,x::xs,h => by
    have first := h 0 x rfl
    have rest := rows_at (a := a+w) xs fun k y hy => by
      have := h (k+1) y (by simpa using hy)
      rwa [show a+w*(k+1) = a+w+w*k by rw [Nat.mul_add]; omega] at this
    simp only [Memory.rows] at rest
    simp only [Nat.mul_zero,Nat.add_zero] at first
    simp [Memory.rows,List.range'_succ,first,rest,Bind.bind,Except.bind,Pure.pure,Except.pure]

section
variable {m : Memory} {machine : Machine} {places : write.Places} {d : Dll}

/-- The slots, or their copy, point at the thunks. -/
theorem stubs_read {rva first : Nat} (h : Loaded m rva (d.imports.val.zipIdx.flatMap (stubParts machine places first)))
    (fits : ∀ p ∈ d.imports.val.zipIdx, StubFits machine places p) :
    Memory.rows (m.pointer (width machine) places.base.val) (width machine) (rva+first) d.imports.val.length =
      .ok (stubsOf places d) := by
  rw [show d.imports.val.length = (stubsOf places d).length by simp [stubsOf]]
  refine rows_at _ fun k x hx => ?_
  simp only [stubsOf,List.getElem?_map,Option.map_eq_some_iff] at hx
  obtain ⟨i,at_k,rfl⟩ := hx
  have mem : (i,k) ∈ d.imports.val.zipIdx := List.mem_zipIdx_iff_getElem?.mpr at_k
  have there := h _ (List.mem_flatMap.mpr ⟨_,mem,List.mem_singleton.mpr rfl⟩)
  have fit := fits _ mem
  simp only [StubFits] at fit
  simp only [at_,← Nat.add_assoc] at there
  have := PeLink.Tables.Memory.number_leBytes there (by rw [← Nat.add_assoc] at fit; rw [show 256 = 2^8 from rfl,← Nat.pow_mul]; exact fit)
  rw [Nat.mul_comm (width machine)]
  simp only [PeLink.Tables.Memory.pointer,this,Bind.bind,Except.bind,CoreLink.require]
  rw [ite_eq_left (by simp; omega)]
  simp only [Pure.pure,Except.pure]
  congr 1; omega

private theorem ended_name {a : Nat} {l : List Std.U8} (clean : Clean l) (x : m.Holds a (raw l))
    (z : m.Holds (a+l.length) [0]) : m.text a = .ok (spelled l) := by
  refine PeLink.Tables.Memory.text_ended (writable_spelled clean) ?_
  rw [ended_spelled,PeLink.Tables.Memory.holds_append,PeBytes.raw_length]
  exact ⟨x,z⟩

theorem names_read (h : Loaded m places.data.val (tableParts machine places d)) (z : Loaded m places.data.val (blankLibrary machine d))
    (sane : Sane places d) :
    m.list (m.importName (width machine)) (width machine) (places.data.val+d.int.val) = .ok (namesOf d) := by
  have hw := widths machine
  have stop := z (zeros (d.int.val+d.imports.val.length*width machine) (width machine)) (by simp [blankLibrary])
  simp only [zeros] at stop
  have room := PeLink.Tables.Memory.holds_fits stop (by rcases hw with e | e <;> simp [e])
  have : d.imports.val.length ≤ d.imports.val.length*width machine := Nat.le_mul_of_pos_right _ (by omega)
  rw [List.length_replicate] at room
  have len : (namesOf d).length = d.imports.val.length := by simp [namesOf]
  refine PeLink.Tables.Memory.list_ok (by rw [len]; omega) ?_ ?_
  · intro k hk
    have hk' : k < d.imports.val.length := by rw [← len]; exact hk
    have at_k := List.getElem?_eq_getElem hk'
    generalize d.imports.val[k] = i at at_k
    have mem : (i,k) ∈ d.imports.val.zipIdx := List.mem_zipIdx_iff_getElem?.mpr at_k
    have here (p) (hp : p ∈ lookupParts machine places d (i,k)) := h p (List.mem_append_right _ (List.mem_cons_of_mem _
      (List.mem_append_left _ (List.mem_flatMap.mpr ⟨_,mem,hp⟩))))
    have entry := here (at_ (d.int.val+k*width machine) (leBytes (width machine) (value machine places.data.val i))) (by simp [lookupParts])
    have sound : PeLink.Tables.Sound m (width machine) (nameOf i,value machine places.data.val i) := by
      cases ord : i.by_ordinal with
      | true => simp only [nameOf,value,ord,ite_true,PeLink.Tables.Sound]; exact ⟨i.hint.hmax,trivial⟩
      | false =>
        have ⟨clean,low_⟩ := sane.names i (List.mem_of_getElem? at_k) ord
        have a := here (at_ (i.hint_name_off.val+2) (raw i.name.bytes.val)) (by simp [lookupParts,ord])
        have blanks (p) (hp : p ∈ blankName i) := z p (List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨i,List.mem_of_getElem? at_k,hp⟩))
        have b := blanks (zeros i.hint_name_off.val 2) (by simp [blankName,ord])
        have c := blanks (zeros (i.hint_name_off.val+2+i.name.bytes.val.length) 1) (by simp [blankName,ord])
        simp only [nameOf,value,ord,Bool.false_eq_true,ite_false,PeLink.Tables.Sound]
        refine ⟨by have := sane.table; omega,low_,PeLink.Tables.Memory.number_leBytes (v := 0) b (by decide),?_⟩
        simp only [at_,zeros,← Nat.add_assoc] at a c
        exact ended_name clean a c
    simp only [at_,← Nat.add_assoc] at entry
    rw [Nat.mul_comm]
    rw [PeLink.Tables.read_name hw sound entry]
    have : (namesOf d)[k]? = some (nameOf i) := by simp [namesOf,at_k]
    rw [List.getElem?_eq_getElem hk] at this
    rw [Option.some.inj this]
  · rw [len,Nat.mul_comm]
    rw [show List.replicate (width machine) (0 : UInt8) = leBytes (width machine) 0 by
      rcases hw with e | e <;> rw [e] <;> decide,← Nat.add_assoc] at stop
    simp [PeLink.Tables.Memory.importName,PeLink.Tables.Memory.number_leBytes stop (Nat.pow_pos (by decide)),
      Bind.bind,Except.bind,Pure.pure,Except.pure]

/-- One row, with everything it leads to. -/
theorem row_read (h : Loaded m places.data.val (tableParts machine places d)) (z : Loaded m places.data.val (blankLibrary machine d))
    (slots : Loaded m places.writable.val (d.imports.val.zipIdx.flatMap (stubParts machine places d.iat.val)))
    (fits : TableFits machine places d) (stubs : ∀ p ∈ d.imports.val.zipIdx, StubFits machine places p) (sane : Sane places d) :
    m.delayRow (width machine) places.base.val (places.data.val+d.descriptor.val) = .ok (some (libraryOf machine places d)) := by
  have row (p) (hp : p ∈ rowParts places d) := h p (List.mem_append_left _ hp)
  have e0 := PeLink.Tables.Memory.number_leBytes (row (at_ d.descriptor.val (leBytes 4 1)) (by simp [rowParts])) (by decide)
  have e1 := PeLink.Tables.Memory.number_leBytes (row (at_ (d.descriptor.val+4) (leBytes 4 (places.data.val+d.name_off.val)))
    (by simp [rowParts])) fits.row.library
  have e2 := PeLink.Tables.Memory.number_leBytes (row (at_ (d.descriptor.val+8) (leBytes 4 (places.writable.val+d.module.val)))
    (by simp [rowParts])) fits.row.handle
  have e3 := PeLink.Tables.Memory.number_leBytes (row (at_ (d.descriptor.val+12) (leBytes 4 (places.writable.val+d.iat.val)))
    (by simp [rowParts])) fits.row.slots
  have e4 := PeLink.Tables.Memory.number_leBytes (row (at_ (d.descriptor.val+16) (leBytes 4 (places.data.val+d.int.val)))
    (by simp [rowParts])) fits.row.lookup
  have n := h (at_ d.name_off.val (raw d.name.bytes.val)) (by simp [tableParts])
  have e := z (zeros (d.name_off.val+d.name.bytes.val.length) 1) (by simp [blankLibrary])
  simp only [at_,zeros,← Nat.add_assoc] at e0 e1 e2 e3 e4 n e
  have pos := sane.table
  have names := names_read h z sane
  have len : (namesOf d).length = d.imports.val.length := by simp [namesOf]
  simp [PeLink.Tables.Memory.delayRow,e0,e1,e2,e3,e4,ended_name sane.library n e,names,len,stubs_read slots stubs,libraryOf,
    CoreLink.require,show places.data.val ≠ 0 by omega,Bind.bind,Except.bind,Pure.pure,Except.pure]

end

end DelayRead
