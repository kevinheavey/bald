import DriverPcItemsDisposition
import Control_bald_input_types
import Control_bald_section_class
import Control_bald_arithmetic
import Control_bald_layout_orphan_diagnostics

/-! Check the scalar call interpretations at the end of a normal
iteration. No heap effects are attributed to these callees. The two
narrowings in InputSectionId are checked even without debug assertions. -/
open Aeneas.Control Aeneas.Control.Data
open Control_bald_input_types Control_bald_section_class
open Control_bald_arithmetic Control_bald_layout_orphan_diagnostics
namespace DriverPcItems.Details
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private def narrow (b : GuardBody) (ty : String) (n : Nat) : Option Nat := do
  guard (n ≤ 0xffffffff)
  let some [⟨"_2", .use (.bool debug)⟩] := b.data.row? 0 | none
  let pc ← b.branch 0 [⟨"_2", .use (.bool debug)⟩] "_2" debug
  let dst ← if debug then do
      let some block ← b.flow[pc]? | none
      guard (b.data.row? pc == some [
        ⟨"_4", .use (.copy "_1" .usize)⟩,
        ⟨"_5", .cast .usize (.read "core::num::{u32}::MAX" .u32)⟩,
        ⟨"_3", .binary .le (.move "_4" .usize) (.move "_5" .usize)⟩,
        ⟨"_8", .other ("&bald_input_types::{" ++ ty ++
          "}::from_usize_unchecked::{promoted_const} with_metadata(const 44usize)")⟩])
      let [.assign .., .assign .., .assign .., .assign .., .check msg] := block.ops | none
      guard (msg == "assert(move _3 == true) else panic(core::panicking::panic(move _8))")
      let .jump k := block.exit | none
      pure k
    else pure pc
  let .ret ← b.checked dst [
    ⟨"_7", .use (.copy "_1" .usize)⟩, ⟨"_6", .cast .u32 (.move "_7" .usize)⟩,
    ⟨"_0", .construct ty none [.move "_6" .u32]⟩] | none
  return n % 2^32

def inputId (file sectionIndex : Nat) : Option (Nat × Nat) := do
  let b : GuardBody := ⟨fn_id,data_fn_id⟩
  let p ← b.jump 0 [
    ⟨"_4", .use (.copy "_1" .usize)⟩,
    ⟨"_3", .call "bald_input_types::{bald_input_types::FileId}::from_usize_unchecked" [.move "_4" .usize]⟩]
  let f ← narrow ⟨fn_file,data_fn_file⟩ "bald_input_types::FileId" file
  let q ← b.jump p [
    ⟨"_6", .use (.copy "_2" .usize)⟩,
    ⟨"_5", .call "bald_input_types::{bald_input_types::SectionId}::from_usize_unchecked" [.move "_6" .usize]⟩]
  let i ← narrow ⟨fn_section,data_fn_section⟩ "bald_input_types::SectionId" sectionIndex
  b.finish q [
    ⟨"_0", .call "bald_input_types::{bald_input_types::InputSectionId}::new"
      [.move "_3" .other,.move "_5" .other]⟩]
  let pack : GuardBody := ⟨fn_pack,data_fn_pack⟩
  let .ret ← pack.checked 0 [
    ⟨"_3", .use (.copy "_1" .other)⟩, ⟨"_4", .use (.copy "_2" .other)⟩,
    ⟨"_0", .construct "bald_input_types::InputSectionId" none [.move "_3" .other,.move "_4" .other]⟩] | none
  return (f,i)

def alignment (n : Nat) : Option Nat := do
  let b : GuardBody := ⟨fn_pow,data_fn_pow⟩
  let pc ← b.jump 0 [
    ⟨"_3", .use (.copy "_1" .u64)⟩, ⟨"_2", .call "core::num::{u64}::is_power_of_two" [.move "_3" .u64]⟩]
  let dst ← b.branch pc [] "_2" (n != 0 && (n &&& (n-1)) == 0)
  b.finish dst [
    ⟨"_5", .use (.copy "_1" .u64)⟩,
    ⟨"_4", .construct "bald_arithmetic::Pow2Alignment" none [.move "_5" .u64]⟩,
    ⟨"_0", .construct "core::option::Option<bald_arithmetic::Pow2Alignment>" (some 1) [.move "_4" .other]⟩]
  return n

def unique (policy : Nat) : Option Bool := do
  let b : GuardBody := ⟨fn_unique,data_fn_unique⟩
  let .ret ← b.checked 0 [
    ⟨"_3", .use (.copy "_1._0" .u8)⟩, ⟨"_2", .binary .and (.move "_3" .u8) (.int .u8 1)⟩,
    ⟨"_0", .binary .ne (.move "_2" .u8) (.int .u8 0)⟩] | none
  return (policy &&& 1) != 0

/-- GNU mode. Neither comparison can succeed on a name shorter than
nine bytes. Inspect the const generic of PartialEq as well as the call. -/
def frame (name : List Nat) : Option Bool := do
  let w : GuardBody := ⟨fn_frame,data_fn_frame⟩
  let p ← w.jump 0 [
    ⟨"_3", .other "&(*_2) with_metadata(read _2.metadata)"⟩, ⟨"_5", .other "&(*(*_1).storage)"⟩,
    ⟨"_4", .call "bald_input_storage::{bald_input_storage::LinkStorage}::lld_input_validation"
      [.move "_5" .other]⟩]
  w.finish p [⟨"_0", .call "bald_section_class::is_eh_frame" [.move "_3" .other,.move "_4" .bool]⟩]
  let b : GuardBody := ⟨fn_check,data_fn_check⟩
  let eq := "core::cmp::impls::{impl core::cmp::PartialEq<&'_0 B> for &'_1 A}::eq"
  let some block ← b.flow[0]? | none
  let [_,_,_,.call _ invocation] := block.ops | none
  guard (invocation == eq ++ "<'27, '28, '35, '36, [u8], [u8; 9usize]>" ++
    "[core::array::equality::{impl core::cmp::PartialEq<[U; N]> for [T]}<u8, u8, 9usize>" ++
    "[core::cmp::impls::{impl core::cmp::PartialEq<u8> for u8}]](move _4, move _5)")
  guard (name.length < 9)
  let a ← b.jump 0 [
    ⟨"_4", .other "&_1"⟩, ⟨"_11", .use (.read "bald_section_class::is_eh_frame::{promoted_const}<'19>" .other)⟩,
    ⟨"_5", .other "&(*_11)"⟩, ⟨"_3", .call eq [.move "_4" .other,.move "_5" .other]⟩]
  let c ← b.branch a [] "_3" false
  let d ← b.branch c [⟨"_6", .use (.copy "_2" .bool)⟩] "_6" false
  let prefixBytes : List Nat := [46,101,104,95,102,114,97,109,101,46]
  let e ← b.jump d [
    ⟨"_7", .other "&(*_1) with_metadata(read _1.metadata)"⟩,
    ⟨"_12", .array (prefixBytes.map fun x => .int .u8 (.ofNat x))⟩,
    ⟨"_10", .other "&_12"⟩, ⟨"_9", .other "&(*_10)"⟩,
    ⟨"_8", .other "unsize_cast<&'38 [u8], 10usize>(move _9)"⟩,
    ⟨"_0", .call "core::slice::{[T]}::starts_with" [.move "_7" .other,.move "_8" .other]⟩]
  b.finish (← b.jump e) []
  return prefixBytes.isPrefixOf name

theorem ids : ∀ k ∈ ([(0,1),(0,3),(0,4),(1,1),(1,2),(1,3)] : List (Nat × Nat)),
    inputId k.1 k.2 = some k := by simp; decide +kernel

theorem scalars : alignment 1 = some 1 ∧ unique 0 = some false ∧
    frame [46,116,101,120,116] = some false ∧ frame [46,100,97,116,97] = some false ∧
    frame [46,98,115,115] = some false := by decide +kernel

theorem rejected : inputId (2^32) 1 = none ∧ alignment 3 = none ∧ unique 1 = some true := by
  decide +kernel

#print axioms ids
#print axioms scalars
#print axioms rejected
end DriverPcItems.Details
