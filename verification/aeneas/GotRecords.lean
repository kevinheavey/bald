import OutputDynRecords
import GotWords
import Straight

/-! Which words of the GOT with an address get a relocation of their own from Bald (`got::Slots::recorded`), and with which address. Such a word then holds what the claim about
whole links asks for. The others have a relocation by name, are in the packed table, or don't change when the file moves. -/
open Aeneas Aeneas.Std Result bald_output_dyn_records bald_output_dyn_records.bald_got_key
namespace GotRecords
variable {σ : Type} [Foreign σ] [Calls σ]

/-- What Bald looks up for the target of a slot: its address, and whether the address moves with the file and has no relocation by name. -/
def Finds (s : got.Slots (σ := σ)) (value : Std.U64) (moves : Bool) : GotTarget → Prop
  | .Global g => ∃ import_ flags, s.imports.contains g = ok import_ ∧ s.flags.val[g.val]? = some flags ∧ s.globals.get g = ok value ∧
      moves = (!import_ && flags.val.testBit 2)
  | .Local f i => ∃ file symbol values, s.files.val[f.val]? = some file ∧ file.symbols.val[i.val]? = some symbol ∧ s.symbols.val[f.val]? = some values ∧
      values.val[i.val]? = some value ∧ moves = (symbol.st_shndx.val != 0xfff1 && symbol.st_shndx.val != 0)

/-- The size of a target with a memory tag, which only AArch64 has. -/
def tag (s : got.Slots (σ := σ)) : GotTarget → Result (Option Std.U64)
  | .Global g => bald_aarch64_memtag.relocations.Tags.global_size s.tags s.files s.resolution g
  | .Local f i => bald_aarch64_memtag.relocations.Tags.size s.tags s.files s.resolution ⟨f,i⟩

theorem resolver (s : got.Slots (σ := σ)) (x86 : s.arch = .X86_64) (t : GotTarget) :
    bald_reloc.ifunc_got_resolver s.arch s.files (s.flags,s.iplt) t = ok false := by
  rw [x86]
  simp [bald_reloc.ifunc_got_resolver,bald_elf_types.Arch.Insts.CoreCmpPartialEqArch.eq,Discriminant.read_discriminant,bald_elf_types.Arch.read_discriminant]

theorem index {α : Type} {l : Slice α} {i : Std.U32} {x : α} (h : l.val[i.val]? = some x) : l.index_usize (UScalar.cast .Usize i) = ok x := by
  have same : (UScalar.cast .Usize i : Std.Usize).val = i.val := by simp
  obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp h
  obtain ⟨y,run,at_⟩ := Straight.result (Slice.index_usize_spec l (UScalar.cast .Usize i) (by rw [same]; exact lt))
  rw [run]
  simp_all

theorem base_bit (flags : Std.U8) : (flags &&& 4#u8 = 0#u8) ↔ flags.val.testBit 2 = false := by
  have : ∀ b : BitVec 8, (b &&& 4#8 = 0#8) ↔ b.toNat.testBit 2 = false := by decide +kernel
  rw [UScalar.eq_equiv_bv_eq]
  exact this flags.bv

/-- **A word gets a relocation exactly if its address moves and nothing else sets it**: no relocation by name, and no place in the packed table. Its addend is the address of the target. -/
theorem recorded {s : got.Slots (σ := σ)} {entry : GotEntry} {t : GotTarget} {addend : Std.I64} {value : Std.U64} {moves : Bool} {merged size : Option Std.U64}
    (x86 : s.arch = .X86_64) (slot : s.got.address_entry entry = ok (some (t,addend))) (finds : Finds s value moves t)
    (pieces : bald_reloc.merged_got_value s.files s.placements s.merged (t,addend) = ok (.Ok merged)) (tagged : tag s t = ok size) :
    s.recorded entry = ok (.Ok (if moves && !(s.packed && size.isNone) then some (merged.getD (core.num.U64.wrapping_add value (IScalar.hcast .U64 addend))) else none)) := by
  have none_ := resolver s x86 t
  have four : bald_reloc_scan.GF_BASE_REL = ok 4#u8 := by unfold bald_reloc_scan.GF_BASE_REL; rfl
  have or_ : ∀ v : Std.U64, core.option.Option.unwrap_or merged v = merged.getD v := by cases merged <;> intro v <;> rfl
  unfold got.Slots.recorded
  cases t with
  | Global g =>
    obtain ⟨import_,flags,contains,flag,get,rfl⟩ := finds
    have flag := index flag
    simp only [tag] at tagged
    cases import_ <;> cases bit : flags.val.testBit 2 <;> cases p : s.packed <;> cases size <;>
      simp [slot,none_,contains,bald_input_types.GlobalId.index,flag,four,lift,base_bit,bit,get,bald_input_types.SymbolValue.resolved_value,pieces,tagged,or_,
        core.result.Result.Insts.CoreOpsTry.branch]
  | Local f i =>
    obtain ⟨file,symbol,values,at_,row,list,get,rfl⟩ := finds
    have at_ := index at_
    have row := index row
    have list := index list
    have get := index get
    simp only [tag] at tagged
    have abs : bald_elf_abi.Sym.is_abs symbol = ok (decide (symbol.st_shndx.val = 0xfff1)) := by
      simp [bald_elf_abi.Sym.is_abs,bald_elf_abi.SHN_ABS,UScalar.eq_equiv]
    have undef : bald_elf_abi.Sym.is_undef symbol = ok (decide (symbol.st_shndx.val = 0)) := by
      simp [bald_elf_abi.Sym.is_undef,bald_elf_abi.SHN_UNDEF,UScalar.eq_equiv]
    by_cases one : symbol.st_shndx.val = 0xfff1 <;> by_cases two : symbol.st_shndx.val = 0 <;> cases p : s.packed <;> cases size <;>
      simp [slot,none_,at_,row,list,get,abs,undef,one,two,bald_input_types.FileId.index,bald_input_types.SymbolId.index,bald_input_types.InputSymbolId.new,lift,
        bald_input_types.SymbolValue.resolved_value,pieces,tagged,or_,core.result.Result.Insts.CoreOpsTry.branch]

/-- An entry for something else than an address gets no such relocation. -/
theorem other {s : got.Slots (σ := σ)} {entry : GotEntry} (slot : s.got.address_entry entry = ok none) : s.recorded entry = ok (.Ok none) := by
  simp [got.Slots.recorded,slot]

open SystemLink.Meaning SystemLink.Stages in
/-- **The word of a target that moves with the file holds its address**, whether Bald writes a relocation or leaves the word to the packed table. -/
theorem moved {s : got.Slots (σ := σ)} {t : GotTarget} {value : Std.U64} {size : Option Std.U64} (x86 : s.arch = .X86_64) (finds : Finds s value true t)
    (pieces : bald_reloc.merged_got_value s.files s.placements s.merged (t,0#i64) = ok (.Ok none)) (tagged : tag s t = ok size)
    {c : Case} {k : SystemLink.Key} {a : Nat} (machine : c.view.machine = .x86)
    (own : ∀ n, s.recorded (.Addr t) = ok (.Ok (some n)) → GotWords.By c a 8 0 n.val) (table : s.recorded (.Addr t) = ok (.Ok none) → GotWords.By c a 8 0 value.val)
    (moves : c.immobile k = false) (stands : c.stands k value.val 0 true = true)
    (inside : (∃ g i off, c.place k = .inside g i off) ∨ (∃ l i, c.place k = .shared l i) ∨ ∃ m, c.place k = .layout m) : Spots.holds c .address k a = true := by
  have run := recorded x86 (entry := .Addr t) (by rfl) finds pieces tagged
  have plus : core.num.U64.wrapping_add value (IScalar.hcast .U64 0#i64) = value := by
    apply UScalar.eq_of_val_eq
    have := value.hBounds
    simp
  refine GotWords.address_moved machine ?_ value.hBounds moves stands inside
  cases both : (s.packed && size.isNone) <;> simp only [both,plus,Bool.true_and,Bool.not_false,Bool.not_true,ite_true,Option.getD_none] at run
  · exact own _ run
  · exact table run

#print axioms recorded
#print axioms other
#print axioms moved
end GotRecords
