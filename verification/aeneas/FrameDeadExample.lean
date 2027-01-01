import FrameDeadUses
import Evaluate
import ForeignFields

/-! A section with a header and the descriptions of two functions, of 16 and 32 bytes. The link drops the second function, or both. -/
open Aeneas Aeneas.Std Result bald_eh_frame_live
open SystemLink.Frames (Record)
open FrameDead FrameDeadUses
namespace FrameDeadExample

/-- `bald-eh-frame-live` calls the shipped reader of records. -/
inductive Shipped
instance : Foreign Shipped := ⟨_root_.bald_eh_frame_read.Record,_root_.bald_eh_frame_read.Error,_root_.bald_eh_frame_read.Records,
  Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit⟩
instance : Calls Shipped := by
  constructor
  foreign_fn bald_eh_frame_live.bald_eh_frame_read.Record.offset => fun x : _root_.bald_eh_frame_read.Record => ok x.offset
  foreign_fn bald_eh_frame_live.bald_eh_frame_read.Record.end => _root_.bald_eh_frame_read.Record.end
  foreign_fn bald_eh_frame_live.bald_eh_frame_read.Record.id => fun x : _root_.bald_eh_frame_read.Record => ok x.id
  foreign_fn bald_eh_frame_live.bald_eh_frame_read.Record.is_cie => fun x : _root_.bald_eh_frame_read.Record => ok (decide (x.id.val = 0))
  foreign_fn bald_eh_frame_live.bald_eh_frame_read.Record.is_fde => fun x : _root_.bald_eh_frame_read.Record => ok (decide (x.id.val ≠ 0))
  foreign_fn bald_eh_frame_live.bald_eh_frame_read.Record.format => fun x : _root_.bald_eh_frame_read.Record => ok (match x.format with | .Dwarf32 => bald_eh_frame_live.bald_eh_frame_read.Format.Dwarf32 | .Dwarf64 => .Dwarf64)
  foreign_fn bald_eh_frame_live.bald_eh_frame_read.Record.id_offset => fun x : _root_.bald_eh_frame_read.Record => ok x.id_offset
  foreign_fn bald_eh_frame_live.bald_eh_frame_read.Record.body => _root_.bald_eh_frame_read.Record.body
  foreign_fn bald_eh_frame_live.bald_eh_frame_read.records => fun bs _ => _root_.bald_eh_frame_read.records bs .Little
  foreign_fn bald_eh_frame_live.bald_eh_frame_read.Records.Insts.CoreIterTraitsIteratorIteratorResultEntryError.next => fun r => do
    let (o,s) ← EhFrame.next r
    ok (o.map (fun
      | .Ok (.Record x) => .Ok (.Record x)
      | .Ok (.Terminator n) => .Ok (.Terminator n)
      | .Err e => .Err e),s)
  foreign_fn bald_eh_frame_live.bald_input_types.ObjectFile.section_bytes => fun object _ => ok (.Ok object.data)
  exact fun _ _ => fail .panic

theorem reader : Nonempty (Reader Shipped) :=
  ⟨⟨id,id,id,fun bs => by
    change _root_.bald_eh_frame_read.records bs .Little = _
    cases _root_.bald_eh_frame_read.records bs .Little <;> simp,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩⟩

def file : List Std.U8 :=
  [20#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,1#u8,122#u8,82#u8,0#u8,1#u8,120#u8,16#u8,1#u8,27#u8,12#u8,7#u8,8#u8,144#u8,1#u8,0#u8,0#u8,
   20#u8,0#u8,0#u8,0#u8,28#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,16#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,
   20#u8,0#u8,0#u8,0#u8,52#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,32#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8]
def data : Slice Std.U8 := .from file (by simp [file]; scalar_tac)
def part : SystemLink.Contribution := ⟨3,".eh_frame",1,2,8,72,0,0,LinkBytes.bytes data.val,#[{offset := 32, code := 2, symbol := 1, addend := 0},{offset := 56, code := 2, symbol := 2, addend := 0}]⟩
def all : _root_.Array Record := match SystemLink.Frames.records part with
  | .ok all => all
  | .error _ => #[]
theorem read : SystemLink.Frames.records part = .ok all := by
  have ok_ : (match SystemLink.Frames.records part with | .ok _ => true | .error _ => false) = true := by decide +kernel
  unfold all
  split at ok_
  · rename_i is; rw [is]
  · cases ok_

/-- The symbols 1 and 2 stand for the sections of the functions. -/
def object : bald_input_types.ObjectFile (σ := Shipped) :=
  let words : Slice Std.U32 := .from [] (by simp)
  { «name» := toStr "a.o", cache_record := none, data := data, e_machine := 62#u16, elf32 := false, big_endian := false, e_flags := 0#u32, origin := (),
    name_flags := (), section_features := (), common_storage := none, has_deplibs := false, attributes_section := none,
    sections := .from [] (by simp), shstrtab := .from [] (by simp),
    symbols := .from [⟨0#u32,0#u8,0#u8,0#u16,0#u64,0#u64⟩,⟨0#u32,3#u8,0#u8,1#u16,0#u64,0#u64⟩,⟨0#u32,3#u8,0#u8,2#u16,0#u64,0#u64⟩] (by simp; scalar_tac), strtab := .from [] (by simp), shndx_ext := words,
    first_global := 3#usize, local_frames := none, relas := (), lazy_relas := .from [] (by simp), storage := (), alloc_rela_count := 2#usize, comdat_groups := .from [] (by simp),
    comdat_order := .from [] (by simp), comdat_offsets := Array.repeat 17#usize 0#u32, comdat_bytes := words, gsym_meta := .from [] (by simp),
    sec_name_lens := .from [] (by simp), sec_class := .from [] (by simp), copied_bytes := 0#u64, section_sizes := (), merge_bytes := 0#u64,
    versioned_globals := false, symbol_features := (), has_merge_symbol := false, may_have_link_order := false, unknown_alloc_type := false,
    nonalloc_relocations := false, link_order_sections := words, version_codes := words, place_hints := words, decompressed := none }

def relas : List bald_elf_abi.Rela := [⟨32#u64,0x100000002#u64,0#i64⟩,⟨56#u64,0x200000002#u64,0#i64⟩]
def rows : bald_reloc_records.Relocations := .Full (.from relas (by simp [relas]; scalar_tac))
theorem table : Table rows relas := ⟨by simp [rows]⟩

/-- What the caller asks of a symbol. -/
def asks (drop : Nat → Bool) : core.ops.function.Fn Unit Std.Usize Bool where
  FnMutInst := { FnOnceInst := { call_once := fun _ n => ok (drop n.val) }, call_mut := fun s n => ok (drop n.val,s) }
  call := fun _ n => ok (drop n.val)
theorem given (drop : Nat → Bool) : Given (asks drop) () drop object 3#usize data := ⟨rfl,rfl,fun _ => rfl⟩
def second (n : Nat) : Bool := n == 2

theorem long : ∀ r ∈ all, r.cie.isSome = true → 12 ≤ r.size := by decide +kernel
theorem short : data.val.length < 2^32-16 := by simp [data,file]
theorem sorted : relas.Pairwise (·.r_offset.val ≤ ·.r_offset.val) := by decide

/-- Only the description of the second function goes, in all three. -/
theorem second_example : ∃ a b c, dead_ranges (asks second) object 3#usize rows () = ok a ∧ collected_ranges (asks second) object 3#usize rows () = ok b ∧ dead_fde_ranges (asks second) object 3#usize rows () = ok c ∧
    List.Forall₂ isPair a.val [(48,72)] ∧ List.Forall₂ isPair b.val [(48,72)] ∧ List.Forall₂ isPair c.val [(48,72)] := by
  obtain ⟨reader⟩ := reader
  obtain ⟨a,ra,ha⟩ := dead_exact reader (given second) table sorted (c := part) rfl short read long
  obtain ⟨b,rb,hb⟩ := collected_exact reader (given second) table sorted (c := part) rfl short read long
  obtain ⟨c,rc,hc⟩ := fde_ranges_exact reader (given second) table sorted (c := part) rfl short read long
  have syms : object.symbols.val.length = 3 := by simp [object]
  exact ⟨a,b,c,ra,rb,rc,by rw [show answer (gone relas (bad object.symbols.val second)) all.toList = [(48,72)] from by decide +kernel] at ha; exact ha,
    by rw [show answer (gone relas (names false object.symbols.val second)) all.toList = [(48,72)] from by decide +kernel] at hb; exact hb,
    by rw [show (all.toList.filter (gone relas (bad object.symbols.val second))).map pair = [(48,72)] from by decide +kernel] at hc; exact hc⟩

def ranges_ : Slice (core.ops.range.Range Std.U64) := .from [⟨0#u64,24#u64⟩,⟨24#u64,48#u64⟩,⟨48#u64,72#u64⟩] (by simp; scalar_tac)
run_def whole : all_records_dead data ranges_

/-- Without both functions, no record is left, and `all_records_dead` says so. -/
theorem whole_example : all_records_dead data ranges_ = ok true ∧ all.size = 3 ∧ ∀ r ∈ all, dead (gone relas (bad object.symbols.val fun _ => true)) all.toList r = true := by
  obtain ⟨b,run,means⟩ := all_dead (c := part) rfl read (g := gone relas (bad object.symbols.val fun _ => true)) (dead_ := ranges_) (by
    rw [show answer (gone relas (bad object.symbols.val fun _ => true)) all.toList = [(0,24),(24,48),(48,72)] from by decide +kernel]
    simp only [ranges_,Slice.from_val]
    exact .cons ⟨rfl,rfl⟩ (.cons ⟨rfl,rfl⟩ (.cons ⟨rfl,rfl⟩ .nil)))
  have yes : b = true := by
    have : b = whole := by have := run.symm.trans whole_run; simpa using this
    exact this
  exact ⟨whole_run,by decide +kernel,means yes⟩

#print axioms second_example
#print axioms whole_example
end FrameDeadExample
