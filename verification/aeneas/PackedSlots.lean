import RelrCollect
import GotRecords
import Straight

/-! Which words of the GOT Bald puts into the packed table of relocations (`GotSlots::site` in `bald-relr-collect`). Another crate writes the ordinary relocations (`GotRecords`). On
x86-64, a word whose address moves with the file is in exactly one of the two. -/
-- `chosen` is for both overflow modes.
set_option linter.unusedSimpArgs false
open Aeneas Aeneas.Std Result bald_relr_collect bald_relr_collect.bald_got_key
namespace PackedSlots
variable {σ τ : Type} [Foreign σ] [Calls σ] [bald_output_dyn_records.Foreign τ] [bald_output_dyn_records.Calls τ]

/-- Whether the address of a target moves with the file and has no relocation by name. -/
def Finds (s : GotSlots (σ := σ)) (moves : Bool) : GotTarget → Prop
  | .Global g => ∃ import_ flags, s.imports.contains g = ok import_ ∧ s.flags.val[g.val]? = some flags ∧ moves = (!import_ && flags.val.testBit 2)
  | .Local f i => ∃ file symbol, s.files.val[f.val]? = some file ∧ file.symbols.val[i.val]? = some symbol ∧ moves = (symbol.st_shndx.val != 0xfff1 && symbol.st_shndx.val != 0)

/-- The size of a target with a memory tag, which only AArch64 has. -/
def tag (s : GotSlots (σ := σ)) : GotTarget → Result (Option Std.U64)
  | .Global g => bald_aarch64_memtag.relocations.Tags.global_size s.tags s.files s.resolution g
  | .Local f i => bald_aarch64_memtag.relocations.Tags.size s.tags s.files s.resolution ⟨f,i⟩

theorem resolver (s : GotSlots (σ := σ)) (x86 : s.arch = .X86_64) (t : GotTarget) : bald_reloc.ifunc_got_resolver s.arch s.files (s.flags,s.iplt) t = ok false := by
  rw [x86]
  simp [bald_reloc.ifunc_got_resolver,bald_elf_types.Arch.Insts.CoreCmpPartialEqArch.eq,Discriminant.read_discriminant,bald_elf_types.Arch.read_discriminant]

theorem moves {s : GotSlots (σ := σ)} {t : GotTarget} {b : Bool} {size : Option Std.U64} (finds : Finds s b t) (tagged : tag s t = ok size) : s.moves t = ok (b && size.isNone) := by
  have four : bald_reloc_scan.GF_BASE_REL = ok 4#u8 := by unfold bald_reloc_scan.GF_BASE_REL; rfl
  unfold GotSlots.moves
  cases t with
  | Global g =>
    obtain ⟨import_,flags,contains,flag,rfl⟩ := finds
    have flag := GotRecords.index flag
    simp only [tag] at tagged
    have set : (flags &&& 4#u8 != 0#u8) = flags.val.testBit 2 := by
      have := GotRecords.base_bit flags
      cases b : flags.val.testBit 2 <;> simp_all only [bne_iff_ne,bne_eq_false_iff_eq,iff_true,iff_false,ne_eq,not_false_eq_true,Bool.true_eq_false]
    simp only [bald_input_types.GlobalId.index,lift,bind_ok,flag,four,set]
    cases import_ <;> cases flags.val.testBit 2 <;> cases size <;> simp [contains,tagged]
  | Local f i =>
    obtain ⟨file,symbol,at_,row,rfl⟩ := finds
    have at_ := GotRecords.index at_
    have row := GotRecords.index row
    simp only [tag] at tagged
    have abs : bald_elf_abi.Sym.is_abs symbol = ok (decide (symbol.st_shndx.val = 0xfff1)) := by
      simp [bald_elf_abi.Sym.is_abs,bald_elf_abi.SHN_ABS,UScalar.eq_equiv]
    have undef : bald_elf_abi.Sym.is_undef symbol = ok (decide (symbol.st_shndx.val = 0)) := by
      simp [bald_elf_abi.Sym.is_undef,bald_elf_abi.SHN_UNDEF,UScalar.eq_equiv]
    by_cases one : symbol.st_shndx.val = 0xfff1 <;> by_cases two : symbol.st_shndx.val = 0 <;> cases size <;>
      simp [at_,row,abs,undef,one,two,bald_input_types.FileId.index,bald_input_types.SymbolId.index,bald_input_types.InputSymbolId.new,lift,tagged]

/-- **The table has a word exactly if its address moves**, no relocation by name sets it, and its target has no memory tag. -/
theorem chosen {s : GotSlots (σ := σ)} {entry : GotEntry} {t : GotTarget} {addend : Std.I64} {b : Bool} {size : Option Std.U64} {base offset : Std.U64} (x86 : s.arch = .X86_64)
    (slot : s.got.address_entry entry = ok (some (t,addend))) (finds : Finds s b t) (tagged : tag s t = ok size) (room : base.val+offset.val < 2^64) :
    ∃ a : Std.U64, a.val = base.val+offset.val ∧ s.site entry (base,offset) = ok (if b && size.isNone then some a else none) := by
  obtain ⟨a,add,wrap,is⟩ := Straight.plus64 base offset (by scalar_tac)
  refine ⟨a,is,?_⟩
  have both := And.intro add wrap
  have place : s.got.address_slot entry = ok (some ⟨t,addend⟩) := by
    simp [bald_got_types.GotTable.address_slot,slot,core.option.Option.map,bald_got_types.GotTable.address_slot.closure.Insts.CoreOpsFunctionFnOnceTuplePairGotTargetI64AddressEntry.call_once]
  by_cases z : addend = 0#i64 <;> cases b <;> cases size <;>
    simp [GotSlots.site,relr_got_site,place,core.option.Try.branch,z,resolver s x86 t,moves finds tagged,both,core.bool.Bool.then_some,lift,
      GotSlots.site.closure.Insts.CoreOpsFunctionFnOnceTupleGotTargetBool.call_once,GotSlots.site.closure_1.Insts.CoreOpsFunctionFnOnceTupleGotTargetBool.call_once]

/-- **Each word whose address moves has one relocation**: an ordinary one, or a place in the packed table. Both crates know the same about the target. -/
theorem partition {s : GotSlots (σ := σ)} {o : bald_output_dyn_records.got.Slots (σ := τ)} {entry : GotEntry} {entry' : bald_output_dyn_records.bald_got_key.GotEntry} {t : GotTarget}
    {t' : bald_output_dyn_records.bald_got_key.GotTarget} {addend : Std.I64} {value : Std.U64} {merged size : Option Std.U64} {base offset : Std.U64}
    (x86 : s.arch = .X86_64 ∧ o.arch = .X86_64) (slot : s.got.address_entry entry = ok (some (t,addend)) ∧ o.got.address_entry entry' = ok (some (t',addend)))
    (finds : Finds s true t ∧ GotRecords.Finds o value true t') (tagged : tag s t = ok size ∧ GotRecords.tag o t' = ok size)
    (pieces : bald_output_dyn_records.bald_reloc.merged_got_value o.files o.placements o.merged (t',addend) = ok (.Ok merged)) (packed : o.packed = true)
    (room : base.val+offset.val < 2^64) :
    (∃ n, o.recorded entry' = ok (.Ok (some n)) ∧ s.site entry (base,offset) = ok none) ∨
      ∃ a : Std.U64, a.val = base.val+offset.val ∧ o.recorded entry' = ok (.Ok none) ∧ s.site entry (base,offset) = ok (some a) := by
  obtain ⟨a,is,site⟩ := chosen x86.1 slot.1 finds.1 tagged.1 room
  have run := GotRecords.recorded x86.2 slot.2 finds.2 pieces tagged.2
  cases size with
  | none => exact .inr ⟨a,is,by simpa [packed] using run,by simpa using site⟩
  | some n => exact .inl ⟨_,by simpa [packed] using run,by simpa using site⟩

#print axioms chosen
#print axioms partition
end PackedSlots
