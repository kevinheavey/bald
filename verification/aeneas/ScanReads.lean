import ScanHeard
import BaldStageBytes
open Aeneas Aeneas.Std Result bald_reloc_scan_x86_64 LinkReference.TlsLower
/-! The scan reads the object that the stages of a link pass on. Both translations take the types from `SharedTypes`, so it is the same object in Lean. -/
namespace Scan.Reads
open Scan.Forms Scan.Static BaldStage
variable {σ : Type} [Foreign σ]

/-- The scan reads a name as the stages do. -/
theorem name_text (table : Slice Std.U8) (at_ : Std.U32) : ∃ s, bald_input_name.c_str table at_ = ok s ∧ nats s = text table at_.val := by
  obtain ⟨s,run,is⟩ := name_exact table at_
  exact ⟨s,run,by rw [is]; simp [text,nats,List.map_drop]⟩

/-- **What the stages know about the symbols of an object is what the scan needs** (`Held.symbols`). `extended`: the object names section 0 as such,
and not through the table for large section numbers. -/
theorem symbols_read {u : Parsed σ} {b f} (read : ReadsTables u b f)
    (extended : ∀ (n : Nat) y s, u.file.symbols.val[n]? = some y → f.symbols[n]? = some s → y.st_shndx.val = 0xffff → s.sect ≠ 0)
    (n : Nat) (s : Relr.Elf.Objects.Symbol) (here : f.symbols[n]? = some s) :
    ∃ y called, u.file.symbols.val[n]? = some y ∧ (s.kind = 6 → y.st_info &&& 15#u8 = 6#u8) ∧ (s.sect = 0 → y.st_shndx = 0#u16) ∧
      bald_input_types.ObjectFile.sym_name u.file y = ok called ∧ nats called = s.name := by
  have lt : n < u.file.symbols.val.length := by rw [read.symbols.1]; exact (Array.getElem?_eq_some_iff.mp here).1
  have at_ := List.getElem?_eq_getElem lt
  have same := read.symbols.2 n _ s at_ here
  generalize u.file.symbols.val[n] = y at at_ same
  obtain ⟨called,run,is⟩ := name_text u.file.strtab y.st_name
  refine ⟨y,called,at_,fun kind => ?_,fun zero => ?_,run,by rw [is,same.spelling]⟩
  · apply UScalar.eq_of_val_eq
    rw [UScalar.val_and]
    change y.st_info.val &&& 15 = 6
    rw [show (15 : Nat) = 2^4-1 from rfl,Nat.and_two_pow_sub_one_eq_mod,same.info]
    exact kind
  · obtain ⟨i,k,vi,ran,number⟩ := same.sect
    have plain := extended n y s at_ here
    rw [zero] at number
    simp only [index,LinkIndex.inputLargeCommon] at number
    have small : ¬ (0xff00 ≤ y.st_shndx.val ∧ y.st_shndx.val ≠ 0xffff) := by
      intro big; rw [ite_eq_left big] at number; simp at number
    have not : y.st_shndx.val ≠ 0xffff := fun e => plain e zero
    have look : Slice.index_usize u.file.symbols i = ok y := by
      simp [Slice.index_usize,vi,at_]
    unfold bald_output_apply_types.bald_input_types.ObjectFile.sym_shndx at ran
    have other : ¬ y.st_shndx = bald_output_apply_types.bald_elf_types.SHN_XINDEX := fun e => not (by rw [e]; simp [bald_output_apply_types.bald_elf_types.SHN_XINDEX])
    simp only [look,bind_ok,other,ite_false] at ran
    have number : k.val = 0 := by rw [ite_eq_right small] at number; simpa using number
    have cast : (UScalar.cast .U32 y.st_shndx).val = y.st_shndx.val := by simp
    apply UScalar.eq_of_val_eq
    rw [← cast,show UScalar.cast .U32 y.st_shndx = k by simpa using ran,number]
    rfl

/-- **A symbol that the reference takes for the resolver of thread-local addresses, the scan does too**, in the object that the stages pass on. -/
theorem resolver_read {u : Parsed σ} {b f} (read : ReadsTables u b f) {n : Nat} {s} (here : f.symbols[n]? = some s) (named : s.name = resolver) :
    Resolver u.file n := by
  have lt : n < u.file.symbols.val.length := by rw [read.symbols.1]; exact (Array.getElem?_eq_some_iff.mp here).1
  have at_ := List.getElem?_eq_getElem lt
  obtain ⟨x,run,is⟩ := name_text u.file.strtab u.file.symbols.val[n].st_name
  exact ⟨_,at_,x,run,by rw [is,(read.symbols.2 n _ s at_ here).spelling,named]⟩

/-- Both translations have this function, and it is the same. -/
theorem same_stored : @bald_input_types.stored = @bald_output_apply_types.bald_input_types.stored := rfl

/-- **The scan reads the bytes of a section where the reference has them**, if the object keeps no decompressed content. -/
theorem bytes_read [Calls σ] {u : Parsed σ} {b f} (read : ReadsTables u b f) (raw : u.file.decompressed = none) {i : Std.Usize} {s} {x : Slice Std.U8}
    (here : f.sections[i.val]? = some s) (stored : s.kind ≠ 8 ∧ s.kind ≠ 0) (fits : s.start + s.size ≤ b.size)
    (ran : bald_input_types.ObjectFile.section_bytes u.file i = ok (.Ok x)) : bytesOf x = b.extract s.start (s.start + s.size) := by
  obtain ⟨h,at_,same⟩ : ∃ h, u.file.sections.val[i.val]? = some h ∧ SameSection h s := by
    have len : u.file.sections.val.length = f.sections.size := by rw [read.sections.length_eq,Array.length_toList]
    obtain ⟨lt,is⟩ := Array.getElem?_eq_some_iff.mp here
    have lt' : i.val < u.file.sections.val.length := by rw [len]; exact lt
    exact ⟨_,List.getElem?_eq_getElem lt',by simpa [is] using (List.forall₂_iff_get.mp read.sections).2 i.val lt' (by simpa using lt)⟩
  have size : u.file.data.val.length = b.size := by rw [← read.bytes]; simp [bytesOf,ByteArray.size]
  have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice bald_elf_abi.Shdr) u.file.sections i = ok (some h) := by
    simp [core.slice.Slice.get,core.slice.index.Usize.get,at_]
  unfold bald_input_types.ObjectFile.section_bytes at ran
  simp only [raw,get,bind_ok] at ran
  obtain ⟨y,run,is⟩ : ∃ y, bald_input_types.stored u.file.data h = ok y ∧ y = x := by
    cases e : bald_input_types.stored u.file.data h <;> rw [e] at ran <;> simp_all
  rw [same_stored] at run
  have := (stored_exact (by rw [same.kind]; exact stored) (by rw [same.start,same.size,size]; exact fits) run).1
  rw [← is,← read.bytes]
  rw [same.start,same.size] at this
  apply ByteArray.ext
  apply Array.toList_inj.mp
  simp [bytesOf,this,List.extract,List.map_take,List.map_drop]

#print axioms name_text
#print axioms symbols_read
#print axioms resolver_read
#print axioms bytes_read
