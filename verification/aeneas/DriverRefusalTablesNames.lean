import DriverRefusalTablesLookup
import DriverRefusalRowsAccess

/-! Check all section names against the string tables of the two
objects, including the null entry and the non-loaded sections. -/
open Aeneas Aeneas.Std Result
namespace LinkReference.Equivalence.DriverRefusalTables
open DriverGnuDomain.MissingPair DriverRefusalRows
open Relr.Elf.Objects (FileInfo readInfoAs)
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private def eh := [46,101,104,95,102,114,97,109,101]
private def plain (ns : List Nat) := ns != eh && !(eh ++ [46]).isPrefixOf ns

private theorem ordinary (s : Slice Std.U8) (safe : plain (s.val.map UScalar.val) = true) :
    bald_input_parse.bald_section_class.is_eh_frame s false = ok false := by
  unfold bald_input_parse.bald_section_class.is_eh_frame
  rw [Stub.equal,bind_ok]
  obtain ⟨notEq,prefix_⟩ := Bool.and_eq_true_iff.mp safe
  have diff : s.val.map UScalar.val ≠ eh := bne_iff_ne.mp notEq
  have ne : s.val ≠ [46#u8,101#u8,104#u8,95#u8,102#u8,114#u8,97#u8,109#u8,101#u8] := by
    intro eq
    apply diff
    rw [eq];rfl
  split
  · rename_i eq
    exact (ne (of_decide_eq_true eq)).elim
  simp only [Bool.false_eq_true,ite_false,lift,bind_ok,core.slice.Slice.starts_with_u8]
  simp only [Bool.not_eq_true'] at prefix_
  exact congrArg ok prefix_

def directory (b : ByteArray) (f : FileInfo) : Bool :=
  (List.range f.sections.size).all fun i =>
    match f.sections[Relr.Elf.Objects.sectionNames b]? with
    | none => false
    | some t =>
      t.kind == 3 &&
        match Relr.Elf.Objects.nameAt b t (Relr.Elf.number b (Relr.Elf.number b 40 8 + 64*i) 4) with
        | .ok ns => plain ns
        | .error _ => false

theorem callerNames : directory first caller = true := by kernel_rfl
theorem providerNames : directory LinkShared.second LinkShared.info₂ = true := by
  have h : (readInfoAs 8 1 LinkShared.second).toOption.map (directory LinkShared.second) =
      some true := by kernel_rfl
  rw [LinkShared.read₂.1] at h
  exact Option.some.inj h

variable {α : Type} [SharedTypes.Foreign α] {u : BaldStage.Parsed α}
  {b : ByteArray} {f : FileInfo}

theorem spelling (read : BaldStage.Reads u b f) (good : directory b f = true)
    {h} (mem : h ∈ u.file.sections.val) :
    ∃ s : Slice Std.U8, BaldStage.text u.file.shstrtab h.sh_name.val = s.val.map UScalar.val ∧
      bald_input_parse.bald_section_class.is_eh_frame s false = ok false := by
  obtain ⟨i,atH⟩ := List.mem_iff_getElem?.mp mem
  have lt := (List.getElem?_eq_some_iff.mp atH).1
  rw [read.sections.length_eq,Array.length_toList] at lt
  have ok_ := List.all_eq_true.mp good i (List.mem_range.mpr lt)
  split at ok_
  · contradiction
  rename_i t atT
  obtain ⟨kind,ok_⟩ := Bool.and_eq_true_iff.mp ok_
  split at ok_
  case h_2 => contradiction
  rename_i ns found
  have spelled := (read.headers i h atH).2 t atT (beq_iff_eq.mp kind) ns found
  let tab := u.file.shstrtab
  let xs := (tab.val.drop h.sh_name.val).takeWhile (fun x => x.val != 0)
  have short : xs.length ≤ Std.Usize.max := by
    exact Nat.le_trans (List.takeWhile_prefix _).length_le (by rw [List.length_drop]; exact (Nat.sub_le ..).trans tab.property)
  let s : Slice Std.U8 := .from xs short
  have eq : BaldStage.text u.file.shstrtab h.sh_name.val = s.val.map UScalar.val := by
    unfold BaldStage.text
    simp only [List.takeWhile_map,s,Slice.from_val,Function.comp_def,xs,tab]
  exact ⟨s,eq,ordinary s (by rw [← eq,spelled];exact ok_)⟩

#print axioms spelling
#print axioms callerNames
#print axioms providerNames
end LinkReference.Equivalence.DriverRefusalTables
