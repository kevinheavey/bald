import DriverPcItemsDisposition
import Control_bald_layout_default_names

/-! Name-dependent calls from the serial classifier. The promoted property
and attribute strings are compared by length alone. Read that length
from the type of the generated PartialEq call. Equality on a slice and
an array of different lengths is false regardless of the array bytes.
Use normal Rust get, starts_with, then and Option residual semantics. -/
open Aeneas.Control Aeneas.Control.Data
open Control_bald_layout_bin_names Control_bald_layout_default_names
namespace DriverPcItems
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private def sliceEq := "core::cmp::impls::{impl core::cmp::PartialEq<&'_0 B> for &'_1 A}::eq"

/-- Only accept comparisons for which the array type itself rules out
equality. The data projection alone omits the const generic argument. -/
private def compareShort (b : GuardBody) (pc : Nat) (n : List Nat) (len : Nat)
    (left arr right dst literal regions : String) : Option Nat := do
  let some blk ← b.flow[pc]? | none
  let [_, _, _, .call target invocation] := blk.ops | none
  let size := toString len ++ "usize"
  guard (target == dst && invocation == sliceEq ++ "<" ++ regions ++ ", [u8], [u8; " ++ size ++
    "]>[core::array::equality::{impl core::cmp::PartialEq<[U; N]> for [T]}<u8, u8, " ++ size ++
    ">[core::cmp::impls::{impl core::cmp::PartialEq<u8> for u8}]](move " ++ left ++ ", move " ++ right ++ ")")
  guard (n.length < len)
  b.jump pc [
    ⟨left, .other "&_1"⟩,
    ⟨arr, .use (.read ("bald_layout_bin_names::" ++ literal) .other)⟩,
    ⟨right, .other ("&(*" ++ arr ++ ")")⟩,
    ⟨dst, .call sliceEq [.move left .other, .move right .other]⟩]

def isProperty (n : List Nat) : Option Bool := do
  let b : GuardBody := ⟨fn_property, data_fn_property⟩
  let p ← compareShort b 0 n 18 "_2" "_4" "_3" "_0"
    "is_gnu_property_section::{promoted_const}<'14>" "'22, '23, '30, '31"
  let .ret ← b.checked p [] | none
  return false

private def joined (b : GuardBody) (p : Nat) : Option Bool := do
  let some [⟨"_0", .use (.bool v)⟩] := b.data.row? p | none
  let q ← b.jump p [⟨"_0", .use (.bool v)⟩]
  b.finish q []
  return v

def isAttributes (n : List Nat) : Option Bool := do
  let b : GuardBody := ⟨fn_attrs, data_fn_attrs⟩
  let p ← compareShort b 0 n 17 "_4" "_18" "_5" "_3"
    "is_riscv_attributes_section::{promoted_const#2}<'31>" "'39, '40, '47, '48"
  let q ← b.branch p [] "_3" false
  let r ← compareShort b q n 15 "_7" "_17" "_8" "_6"
    "is_riscv_attributes_section::{promoted_const#1}<'49>" "'57, '58, '65, '66"
  let s ← b.branch r [] "_6" false
  let t ← compareShort b (← b.jump s) n 15 "_14" "_16" "_15" "_13"
    "is_riscv_attributes_section::{promoted_const}<'67>" "'71, '72, '79, '80"
  joined b (← b.branch t [] "_13" false)

/-- GNU (lld=false), so a short name bypasses both families of matches. -/
def isPriority (n : List Nat) : Option Bool := do
  let b : GuardBody := ⟨fn_priority, data_fn_priority⟩
  let p ← b.branch 0 [
    ⟨"_19", .use (.copy "_1.metadata" .usize)⟩, ⟨"_18", .use (.move "_19" .usize)⟩,
    ⟨"_20", .use (.int .usize 11)⟩, ⟨"_21", .binary .eq (.move "_18" .usize) (.move "_20" .usize)⟩]
    "_21" (n.length == 11)
  let q ← b.jump p [⟨"_3", .use (.bool false)⟩]
  let r ← b.branch q [] "_3" false
  joined b (← b.branch r [⟨"_22", .use (.copy "_2" .bool)⟩] "_22" false)

def textGroup (n : List Nat) : Option Nat := do
  let b : GuardBody := ⟨fn_group, data_fn_group⟩
  let p ← b.branch 0 [
    ⟨"_5", .use (.copy "_1.metadata" .usize)⟩, ⟨"_4", .use (.move "_5" .usize)⟩,
    ⟨"_6", .use (.int .usize 9)⟩, ⟨"_7", .binary .ge (.move "_4" .usize) (.move "_6" .usize)⟩]
    "_7" (n.length >= 9)
  let some [⟨"_0", .use (.int .u8 (.ofNat v))⟩] := b.data.row? p | none
  b.finish p [⟨"_0", .use (.int .u8 (.ofNat v))⟩]
  return v

def short (n : List Nat) : Option (Bool × Bool × Bool × Nat) := do
  return (← isProperty n, ← isAttributes n, ← isPriority n, ← textGroup n)

def discarded (n : List Nat) : Option Bool := do
  let b : GuardBody := ⟨fn_discarded, data_fn_discarded⟩
  let p ← b.jump 0 [
    ⟨"_6", .other "&(*_3) with_metadata(read _3.metadata)"⟩,
    ⟨"_5", .call "core::slice::{[T]}::get" [.move "_6" .other, .int .usize 1]⟩]
  let x ← n[1]?
  let q ← b.pick p [] (.variant "_5") "core::option::Option::Some"
  let r ← b.pick q [] (.value "copy (*(_5 as variant core::option::Option::Some)._0)") (toString x ++ "u8")
  let s ← b.jump r [⟨"_4", .use (.bool false)⟩]
  b.boolRet (← b.branch s [] "_4" false)

/-- With replacing_script false the function returns the slice borrowed
from the default name call. The supplied function specializes that call
to the same object name, machine and naming rules. -/
def scripted (f : List Nat → Option (List Nat)) (n : List Nat) : Option (List Nat) := do
  let b : GuardBody := ⟨fn_scripted, data_fn_scripted⟩
  let p ← b.branch 0 [⟨"_5", .use (.copy "_4.replacing_script" .bool)⟩] "_5" false
  let q ← b.jump p [
    ⟨"_7", .other "&(*(*_1).name) with_metadata(read (*_1).name.metadata)"⟩,
    ⟨"_8", .use (.copy "(*_1).e_machine" .u16)⟩,
    ⟨"_9", .other "&(*_2) with_metadata(read _2.metadata)"⟩,
    ⟨"_10", .use (.copy "_4" .other)⟩,
    ⟨"_6", .call "bald_layout_bin_names::default_orphan_name"
      [.move "_7" .other, .move "_8" .u16, .move "_9" .other, .move "_10" .other]⟩]
  b.finish q [⟨"_0", .other "&(*_6) with_metadata(read _6.metadata)"⟩]
  f n

private def noSuffix (n : List Nat) : Option Unit := do
  let b : GuardBody := ⟨fn_suffix, data_fn_suffix⟩
  let p ← b.jump 0 [
    ⟨"_6", .other "&(*_3) with_metadata(read _3.metadata)"⟩,
    ⟨"_8", .use (.read "bald_layout_bin_names::decompressed_debug_suffix::PREFIX" .other)⟩,
    ⟨"_7", .other "&(*_8) with_metadata(read _8.metadata)"⟩,
    ⟨"_5", .call "core::slice::{[T]}::starts_with" [.move "_6" .other, .move "_7" .other]⟩]
  let q ← b.branch p [] "_5" ((".zdebug_".toList.map Char.toNat).isPrefixOf n)
  let r ← b.jump q [⟨"_4", .use (.bool false)⟩]
  b.finish r [
    ⟨"_13", .other "&(*_3) with_metadata(read _3.metadata)"⟩,
    ⟨"_12", .construct "bald_layout_bin_names::decompressed_debug_suffix::{closure#1}<'174, '175, '176, '177>"
      none [.move "_13" .other]⟩,
    ⟨"_0", .call "core::bool::{bool}::then" [.move "_4" .bool, .move "_12" .other]⟩]

/-- No .zdebug_ prefix. The inner None represents the actual return,
the outer Option tracks success of the ULLBC check. -/
def debugName (n : List Nat) : Option (Option (List Nat)) := do
  let b : GuardBody := ⟨fn_rename, data_fn_rename⟩
  let p ← b.jump 0 [
    ⟨"_8", .other "&(*_2)"⟩, ⟨"_9", .use (.copy "_3" .usize)⟩,
    ⟨"_10", .other "&(*_4) with_metadata(read _4.metadata)"⟩,
    ⟨"_7", .call "bald_layout_bin_names::decompressed_debug_suffix"
      [.move "_8" .other, .move "_9" .usize, .move "_10" .other]⟩]
  noSuffix n
  let q ← b.jump p [
    ⟨"_6", .call "core::option::{impl core::ops::try_trait::Try for core::option::Option<T>}::branch"
      [.move "_7" .other]⟩]
  let r ← b.pick q [] (.variant "_6") "core::ops::control_flow::ControlFlow::Break"
  let s ← b.jump r [
    ⟨"_11", .use (.copy "(_6 as variant core::ops::control_flow::ControlFlow::Break)._0" .other)⟩,
    ⟨"_12", .use (.copy "_11" .other)⟩,
    ⟨"_0", .call "core::option::{impl core::ops::try_trait::FromResidual<core::option::Option<!>> for core::option::Option<T>}::from_residual"
      [.move "_12" .other]⟩]
  b.finish s []
  return none

theorem ordinaryNames :
    ∀ name ∈ [".text", ".data", ".bss"],
      let n := name.toList.map Char.toNat
      short n = some (false, false, false, 5) ∧ discarded n = some false ∧
      debugName n = some none ∧ scripted some n = some n := by
  simp
  decide +kernel

theorem outsideNames :
    short (".init_array".toList.map Char.toNat) = none ∧
    discarded (".gnu_debuglink".toList.map Char.toNat) = none ∧
    debugName (".zdebug_info".toList.map Char.toNat) = none := by
  decide +kernel

#print axioms ordinaryNames
#print axioms outsideNames
end DriverPcItems
