import RelaFields
import Control_bald_elf_abi
import Observe

open Aeneas.Control.Data Control_bald_output_dyn_relocs
open Control_bald_output_dyn_records Control_bald_output_plt Control_bald_elf_types
open Control_bald_elf_abi (data_fn_narrow)
open Relr.Dynamic.Emit Observe Observe.Math ElfExpr RelaFields
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

namespace Strides

def stride (t : Table) : Bool :=
  writes t [
    (8,"_15",.binary (.add .panic) (.copy "_14" .usize) (.int .usize 24)),
    (11,"_20",.binary (.add .panic) (.copy "(*_3)" .usize) (.int .usize 24)),
    (11,"(*_3)",.use (.move "_20" .usize))]

theorem widths : stride data_fn_put && writes data_fn_fast [
    (4,"_18",.call "core::num::{usize}::checked_mul" [.move "_19" .usize,.int .usize 24])] := by
  decide +kernel

/-- On the ELF64 path put_reloc advances the cursor after copying one record.
Wire.lean checks the branch, copy and update order. -/
def recordWidth (t : Table) : Option Nat := do
  let .binary (.add .panic) (.copy "(*_4)" .usize) (.int .usize (.ofNat n)) ←
    at? t 46 "_21" | none
  guard (writes t [
    (43,"_13",.use (.copy "(*_4)" .usize)), (43,"_15",.use (.copy "(*_4)" .usize)),
    (43,"_16",.binary (.add .panic) (.copy "_15" .usize) (.int .usize n)),
    (43,"_14",.use (.move "_16" .usize)),
    (43,"_12",.construct "core::ops::range::Range<usize>" none [.move "_13" .usize,.move "_14" .usize]),
    (44,"_20",.other "&_5"), (44,"_19",.other "&(*_20)"),
    (44,"_18",.call "bytemuck::bytes_of" [.move "_19" .other]),
    (45,"_8",.call "core::slice::{[T]}::copy_from_slice" [.move "_9" .other,.move "_17" .other]),
    (46,"(*_4)",.use (.move "_21" .usize))])
  return n

/-- Successful ELF32 RELA writes advance by the length returned by put_reloc32. -/
def recordWidth32 (t narrow : Table) : Option Nat := do
  let .construct "core::result::Result<usize, bald_elf_abi::Elf32RangeError>" (some 0)
      [.int .usize (.ofNat n)] ← at? narrow 7 "_0" | none
  guard (writes t [
    (4,"_32",.use (.copy "(*_4)" .usize)),
    (4,"_34",.use (.copy "(*_4)" .usize)),
    (4,"_35",.binary (.add .panic) (.copy "_34" .usize) (.int .usize n)),
    (4,"_33",.use (.move "_35" .usize)),
    (4,"_31",.construct "core::ops::range::Range<usize>" none [.move "_32" .usize,.move "_33" .usize]),
    (5,"_37",.other "&_5"),(5,"_36",.other "&(*_37)"),
    (5,"_26",.call "bald_elf_abi::put_reloc32" [.move "_27" .other,.move "_36" .other,.bool true]),
    (8,"_40",.use (.copy "(_25 as variant core::ops::control_flow::ControlFlow::Continue)._0" .usize)),
    (8,"_24",.use (.copy "_40" .usize)),
    (8,"_41",.binary (.add .panic) (.copy "(*_4)" .usize) (.copy "_24" .usize)),
    (8,"(*_4)",.use (.move "_41" .usize))])
  return n

/-- `put_reloc` moves on by the size of the record. -/
theorem records : recordWidth data_fn_writeRel = some 24 ∧ recordWidth32 data_fn_writeRel data_fn_narrow = some 12 := ⟨rfl,rfl⟩

end Strides

private def matchesRow (s : Sources) (r : Request) := RelaFields.read s r == some (Mir.fields r)

private def call (name x : String) := Rhs.call ("bald_elf_arch_dynamic::r_" ++ name) [.move x .other]
private def zero := Rhs.use (.int .i64 0)
def main : IO Unit := do
  require fn_fast [(19,"u8, 24usize>"), (30,"::bytes_of"), (31,"::copy_from_slice")]
  require fn_put [(8,"::index_mut"), (9,"::bytes_of"), (10,"::copy_from_slice")]
  rejectChanges data_fn_copyRel (fun t => matchesRow {copy := t} (.copy 11 7))
    [(0,"_10",call "glob_dat" "_11")]
  rejectChanges data_fn_iplt (fun t => matchesRow {iplt := t} (.iplt 11 7 15)) [(32,"_69",zero)]
  rejectChanges data_fn_ifunc (fun t => matchesRow {ifunc := t} (.indirect 11 7 15)) [(77,"_119",zero)]
  rejectChanges data_fn_dynamic (fun t => matchesRow {dynamic := t} (.relative 11 7))
    [(183,"_277",call "relative" "_278")]
  rejectChanges data_fn_jump (fun t => slot {jump := t} 11 3 19 == some [11,(3 <<< 32) ||| 7,19])
    [(2,"_8",.binary (.shl .panic) (.move "_9" .u64) (.int .i32 31))]
  rejectChanges data_fn_tls (fun t =>
      [.tp 11 7 3 19, .moduleOff 11 7 3, .moduleId 11 7 3, .descLocal 11 7 23 17].all
        (matchesRow {tls := t}))
    [(58,"_62",call "dtpoff" "_63"), (130,"_187",call "dtpmod" "_188"),
     (120,"_147",call "dtpoff" "_148"), (273,"_263",call "tpoff64" "_264"),
     (264,"_246",.call "core::num::{u64}::wrapping_add" [.move "_247" .u64,.move "_251" .u64]),
     (63,"_82",zero), (129,"_180",.binary (.add .panic) (.copy "_177" .u64) (.int .u64 4))]
  rejectChanges data_fn_fast (fun t => matchesRow {fast := t} (.fast 11 7 3))
    [(29,"_70",.binary (.shl .panic) (.move "_71" .u64) (.int .i32 24))]
  rejectChanges data_fn_put Strides.stride
    [(8,"_15",.binary (.add .panic) (.copy "_14" .usize) (.int .usize 16)),
     (11,"_20",.binary (.add .panic) (.copy "(*_3)" .usize) (.int .usize 16))]
  require fn_writeRel [(44,"::bytes_of"), (45,"::copy_from_slice")]
  rejectChanges data_fn_writeRel (fun t => Strides.recordWidth t == some 24)
    [(46,"_21",.binary (.add .panic) (.copy "(*_4)" .usize) (.int .usize 12))]
  rejectChanges data_fn_writeRel (fun t => Strides.recordWidth32 t data_fn_narrow == some 12)
    [(4,"_35",.binary (.add .panic) (.copy "_34" .usize) (.int .usize 8))]
  IO.println "Checked 16 RELA constructors, the widths of records and 17 mutations."
