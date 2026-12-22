import Control_bald_input_cache_format
import Control_bald_input_patch_spans
import Control_bald_elf_replace_image
import LinkDemandMir
import Operands

/-! Extract the size-summary and previous-image operations at their typed
operands. Successful table iteration, the machine test and the behavior
of Entry::and_modify/or_insert are the boundaries of this projection. -/
namespace DemandCache
open Aeneas.Control Aeneas.Control.Data Observe LinkDemand
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Control_bald_input_cache_format in
def header : Option (Nat × Rhs × Rhs) := do
  let addr := "bald_input_cache_format::HEADER_SIZE_RELOCATIONS"
  let some (.use (.int .usize (.ofNat offset))) := at? data_fn_sizeByte 0 "_0" | none
  guard (writes data_fn_saveSize [
    (1,"_7",.use (.copy "_1" .other)),
    (1,"_9",.other "&two-phase-mut (*_3) with_metadata(read _3.metadata)"),
    (1,"_6",.call "bald_input_cache_format::{bald_input_cache_format::CacheHeader}::encode_prefix"
      [.move "_7" .other,.move "_8" .other,.move "_9" .other,.move "_10" .usize])])
  guard (writes data_fn_prefixSize [
    (28,"_100",.use (.copy "_1.size_relocations" .bool)),
    (28,"_101",.use (.read addr .usize))])
  -- `decode` hands the prefix reader all of the bytes and their length.
  let whole := "&(*_1) with_metadata(read _1.metadata)"
  guard (writes data_fn_loadWhole [
    (0,"_2",.other whole),(0,"_4",.other whole),
    (0,"_3",.call "core::slice::{[T]}::len" [.move "_4" .other]),
    (1,"_0",.call "bald_input_cache_format::{bald_input_cache_format::CacheHeader}::decode_prefix"
      [.move "_2" .other,.move "_3" .usize])])
  guard (writes data_fn_loadSize [
    (125,"_267",.use (.read addr .usize)),
    (125,"_266",.use (.copy "(*_1)[copy _267]" .u8))])
  let args ← fieldArgs data_fn_loadSize 125 "_70" "bald_input_cache_format::CacheHeader"
  let idx := layout_Header.fields.findIdx (fun f => f.1 == "size_relocations")
  guard (args[idx]? == some (.move "_265" .bool))
  return (offset,← at? data_fn_prefixSize 28 "(*_3)[copy _101]",← at? data_fn_loadSize 125 "_265")

def access (flag : Bool) (byte : Nat) : Option (Nat × Nat × Bool) := do
  let (offset,store,load) ← header
  let .cast .u8 (.move "_100" .bool) := store | none
  let .binary .ne (.move "_266" .u8) (.int .u8 (.ofNat n)) := load | none
  return (offset,flag.toNat,byte != n)

theorem header_eq (flag : Bool) (byte : Nat) :
    access flag byte = some (Mir.sizeByte,Mir.writeFlag flag,Mir.readFlag byte) := by
  have known : header = some (103,.cast .u8 (.move "_100" .bool),
      .binary .ne (.move "_266" .u8) (.int .u8 0)) := by decide +kernel
  unfold access
  rw [known]
  cases flag <;> rfl

open Control_bald_input_patch_spans in
def kinds : Option (Nat × Nat) := do
  guard (fn_sizeMachine == #[some ⟨[.assign "_1" "bald_elf_types::Arch::X86_64 {  }",
    .assign "_0" "&_1"],.ret⟩])
  let g := bool_fn_sawSize
  guard (g.edge? 27 == some (.branch (.move "_38" .bool) 28 31) &&
    g.edge? 29 == some (.jump 32) && g.edge? 30 == some (.jump 32) && g.edge? 31 == some (.jump 32))
  guard (writes data_fn_sawSize [
    (6,"_10",.use (.bool false)),(26,"_29",.use (.copy "_31.1" .u32)),
    (26,"_39",.other "&_6"),(26,"_40",.other "&(*_163)"),
    (26,"_38",.call "bald_elf_types::{impl core::cmp::PartialEq<bald_elf_types::Arch> for bald_elf_types::Arch}::eq"
      [.move "_39" .other,.move "_40" .other]),
    (29,"_37",.use (.bool true)),(30,"_37",.use (.bool false)),(31,"_37",.use (.bool false)),
    (32,"_10",.binary .or (.copy "_10" .bool) (.move "_37" .bool)),
    (15,"_147",.use (.copy "_10" .bool)),
    (15,"(*_5)",.binary .or (.copy "(*_5)" .bool) (.move "_147" .bool))])
  let some (.use (.read path .other)) := at? data_fn_sawSize 26 "_163" | none
  guard ("bald_input_patch_spans::relocations::windows_for::{promoted_const#5}<".toList.isPrefixOf path.toList)
  let some (some b) := fn_sawSize[28]? | none
  let .switch (.value "copy _29") [(lo,29),(hi,29)] (some 30) := b.exit | none
  guard (lo == "32u32" && hi == "33u32")
  return (32,33)

theorem table_eq (x86 previous : Bool) (types : List Nat) :
    kinds.map (fun (a,b) => previous || types.foldl
      (fun seen k => seen || (x86 && (k == a || k == b))) false) =
      some (Mir.table x86 previous types) := by
  have arms : kinds = some (32,33) := by decide +kernel
  rw [arms]
  rfl

open Control_bald_elf_replace_image in
def duplicate : Option Nat := do
  let option := "core::option::Option<bald_elf_replace_elf::Symbol>"
  let map := "std::collections::hash::map::{std::collections::hash::map::HashMap<K, V, S, A>}"
  let mapEntry := "std::collections::hash::map::{std::collections::hash::map::Entry<'a, K, V, A>}"
  -- The hit iterator supplies both the lookup key and the symbol used on first insertion.
  guard (writes data_fn_globals [
    (69,"_95",.use (.copy "(_92 as variant core::option::Option::Some)._0.0" .other)),
    (69,"_96",.use (.copy "(_92 as variant core::option::Option::Some)._0.1" .other)),
    (69,"_100",.other "&two-phase-mut _88"),
    (69,"_101",.other "&(*_95) with_metadata(read _95.metadata)"),
    (69,"_99",.call (map ++ "::entry") [.move "_100" .other,.move "_101" .other]),
    (70,"_98",.call (mapEntry ++ "::and_modify") [.move "_99" .other,.move "_102" .other]),
    (71,"_104",.use (.copy "_96" .other)),
    (71,"_103",.construct option (some 1) [.move "_104" .other]),
    (71,"_97",.call (mapEntry ++ "::or_insert") [.move "_98" .other,.move "_103" .other])])
  guard (writes data_fn_ambiguous [
    (0,"_3",.use (.move "_2.0" .other)),(0,"(*_3)",.use (.move "_4" .other))])
  let some (.construct ty (some variant) []) := at? data_fn_ambiguous 0 "_4" | none
  guard (ty == option)
  return variant

theorem previous_eq (hits : List Nat) :
    duplicate.map (fun tag =>
      (hits.foldl (fun (seen : Option (Option Nat)) size =>
        some (if seen.isSome && tag == 0 then none else some size)) none).join) =
      some (Mir.previous hits) := by
  have handler : duplicate = some 0 := by decide +kernel
  rw [handler]
  simp [Mir.previous]
  rfl

#print axioms header_eq
#print axioms table_eq
#print axioms previous_eq
end DemandCache
