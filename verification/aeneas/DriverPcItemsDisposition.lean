import Control_bald_layout_bin_names
import Control_bald_layout_bin_classify
import Control_bald_elf_section_contracts

/-! Normal ULLBC paths for the metadata and disposition calls in the
serial classifier. Each walk starts at entry, checks the complete typed
writes at each reached block and follows the generated successor. A
missing path is outside this check, never a successful discard.

The object index is in bounds, the machine is x86-64 with either warning
policy. External values interpreted here are ELF constants from
bald-elf-types, the promoted Gnu, .gnu.warning and 'g' constants, equality on
warning policy, and Result::branch on Ok. As with other control proofs,
borrows, successful drops and the absence of unwinding are external. -/

open Aeneas.Control Aeneas.Control.Data
open Control_bald_layout_bin_names Control_bald_layout_bin_classify Control_bald_elf_section_contracts
namespace DriverPcItems
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

structure GuardBody where
  flow : Program
  data : Table

def GuardBody.checked (b : GuardBody) (pc : Nat) (row : List Write) : Option Exit := do
  let some blk ← b.flow[pc]? | none
  guard (b.data.row? pc == some row)
  guard (blk.ops.all fun op => match op with
    | .assign .. | .call .. | .drop .. | .mention .. => true
    | _ => false)
  return blk.exit

def GuardBody.jump (b : GuardBody) (pc : Nat) (row : List Write := []) : Option Nat := do
  let .jump dst ← b.checked pc row | none
  return dst

def GuardBody.pick (b : GuardBody) (pc : Nat) (row : List Write) (test : Test) (key : String) :
    Option Nat := do
  let .switch op arms fallback ← b.checked pc row | none
  guard (op == test)
  arms.lookup key <|> fallback

def GuardBody.branch (b : GuardBody) (pc : Nat) (row : List Write) (reg : String) (v : Bool) :=
  b.pick pc row (.value ("move " ++ reg)) (toString v)

def GuardBody.finish (b : GuardBody) (pc : Nat) (row : List Write) : Option Unit := do
  let .ret ← b.checked (← b.jump pc row) [] | none
  return ()

def GuardBody.boolRet (b : GuardBody) (pc : Nat) : Option Bool := do
  let some [⟨"_0", .use (.bool v)⟩] := b.data.row? pc | none
  b.finish pc [⟨"_0", .use (.bool v)⟩]
  return v

/-- No section name lookup on a non-note header of a final link. -/
def discardBuildId (kind : Nat) : Option Bool := do
  let b : GuardBody := ⟨fn_build, data_fn_build⟩
  let p ← b.branch 0 [⟨"_4", .use (.copy "_3" .bool)⟩] "_4" false
  let q ← b.branch p [
    ⟨"_7", .use (.copy "_2" .usize)⟩,
    ⟨"_6", .use (.copy "(*(*_1).sections)[copy _7].sh_type" .u32)⟩,
    ⟨"_5", .binary .eq (.move "_6" .u32) (.read "bald_elf_types::SHT_NOTE" .u32)⟩]
    "_5" (kind == 7)
  b.boolRet (← b.jump q)

private def emptyArm : Option Bool := do
  let b : GuardBody := ⟨fn_emptyArm, data_fn_emptyArm⟩
  let p ← b.branch 0 [
    ⟨"_4", .use (.copy "(*_1).e_machine" .u16)⟩,
    ⟨"_3", .binary .eq (.move "_4" .u16) (.read "bald_elf_types::EM_ARM" .u16)⟩]
    "_3" (62 == 40)
  b.boolRet p

private def memtag (kind : Nat) : Option Bool := do
  let b : GuardBody := ⟨fn_memtag, data_fn_memtag⟩
  let p ← b.branch 0 [
    ⟨"_5", .use (.copy "_2" .usize)⟩,
    ⟨"_4", .use (.copy "(*(*_1).sections)[copy _5].sh_type" .u32)⟩,
    ⟨"_3", .binary .eq (.move "_4" .u32) (.int .u32 0x70000007)⟩]
    "_3" (kind == 0x70000007)
  b.boolRet p

private def resultBool := "core::result::Result<bool, anyhow::Error>"

private def excluded (flags kind : Nat) : Option Bool := do
  let b : GuardBody := ⟨fn_excluded, data_fn_excluded⟩
  let p ← b.jump 0 [
    ⟨"_5", .use (.copy "_2" .usize)⟩, ⟨"_4", .other "&(*(*_1).sections)[copy _5]"⟩,
    ⟨"_7", .other "&(*_1)"⟩, ⟨"_8", .use (.copy "_2" .usize)⟩,
    ⟨"_6", .call "bald_layout_bin_classify::memtag_membership" [.move "_7" .other, .move "_8" .usize]⟩]
  let q ← b.branch p [] "_6" (← memtag kind)
  let r ← b.branch q [
    ⟨"_11", .use (.copy "(*_4).sh_flags" .u64)⟩,
    ⟨"_10", .binary .and (.move "_11" .u64) (.read "bald_elf_types::SHF_LINK_ORDER" .u64)⟩,
    ⟨"_9", .binary .eq (.move "_10" .u64) (.int .u64 0)⟩] "_9" (flags &&& 128 == 0)
  let some [⟨"_0", .construct _ (some 0) [.bool v]⟩] := b.data.row? r | none
  let s ← b.jump r [⟨"_0", .construct resultBool (some 0) [.bool v]⟩]
  b.finish s []
  return v

/-- The non-ARM, non-memtag, no-link-order path, including the return
of the inner Result through the caller's question mark. -/
def droppedFinal (flags kind : Nat) : Option Bool := do
  let b : GuardBody := ⟨fn_dropped, data_fn_dropped⟩
  let p ← b.jump 0 [
    ⟨"_6", .other "&(*_1)"⟩, ⟨"_7", .use (.copy "_2" .usize)⟩,
    ⟨"_5", .call "bald_elf_section_contracts::empty_arm_exidx" [.move "_6" .other, .move "_7" .usize]⟩]
  let q ← b.branch p [] "_5" (← emptyArm)
  let r ← b.jump q [
    ⟨"_10", .other "&(*_1)"⟩, ⟨"_11", .use (.copy "_2" .usize)⟩, ⟨"_12", .use (.copy "_3" .bool)⟩,
    ⟨"_9", .call "bald_layout_bin_classify::excluded_final_metadata"
      [.move "_10" .other, .move "_11" .usize, .move "_12" .bool]⟩]
  let v ← excluded flags kind
  let s ← b.jump r [
    ⟨"_8", .call "core::result::{impl core::ops::try_trait::Try for core::result::Result<T, E>}::branch"
      [.move "_9" .other]⟩]
  let t ← b.pick s [] (.variant "_8") "core::ops::control_flow::ControlFlow::Continue"
  let u ← b.jump t [
    ⟨"_15", .use (.copy "(_8 as variant core::ops::control_flow::ControlFlow::Continue)._0" .bool)⟩,
    ⟨"_4", .use (.copy "_15" .bool)⟩]
  b.finish (← b.jump u) [⟨"_0", .construct resultBool (some 0) [.move "_4" .bool]⟩]
  return v

private def irrelevant (kind : Nat) : Option Bool := do
  let b : GuardBody := ⟨fn_irrelevant, data_fn_irrelevant⟩
  b.boolRet (← b.pick 0 [] (.value "copy _1") (toString kind ++ "u32"))

def GuardBody.checkType (b : GuardBody) (kind : Nat) : Option Nat := do
  let some [⟨"_5", .use (.bool debug)⟩] := b.data.row? 0 | none
  let p ← b.branch 0 [⟨"_5", .use (.bool debug)⟩] "_5" debug
  if !debug then return p
  let q ← b.jump p [
    ⟨"_7", .use (.copy "(*_1).sh_type" .u32)⟩,
    ⟨"_6", .call "bald_layout_bin_names::name_irrelevant_type" [.move "_7" .u32]⟩]
  let r ← b.branch q [] "_6" (← irrelevant kind)
  b.jump (← b.jump r)

private def policyEq :=
  "bald_input_policy::warnings::{impl core::cmp::PartialEq<bald_input_policy::warnings::Sections> for bald_input_policy::warnings::Sections}::eq"

/-- Check both warning policies before reading the flags. The
only accepted result is the generated Placed constructor. -/
def dispositionWith (flags kind : Nat) (warnings : Bool) (n : List Nat) : Option Bool := do
  let b : GuardBody := ⟨fn_disposition, data_fn_disposition⟩
  let p ← b.checkType kind
  let q ← b.jump p [
    ⟨"_14", .other "&_4"⟩,
    ⟨"_65", .use (.read "bald_layout_bin_names::section_disposition_in::{promoted_const#4}<'83, '84>" .other)⟩,
    ⟨"_15", .other "&(*_65)"⟩, ⟨"_13", .call policyEq [.move "_14" .other, .move "_15" .other]⟩]
  let next ← b.branch q [] "_13" warnings
  let r ← if warnings then do
      guard (n.length < 12)
      let pc ← b.jump next [
        ⟨"_17", .other "&_2"⟩,
        ⟨"_64", .use (.read "bald_layout_bin_names::section_disposition_in::{promoted_const#3}<'113, '114>" .other)⟩,
        ⟨"_18", .other "&(*_64)"⟩,
        ⟨"_16", .call "core::cmp::impls::{impl core::cmp::PartialEq<&'_0 B> for &'_1 A}::eq"
          [.move "_17" .other,.move "_18" .other]⟩]
      b.branch pc [] "_16" false
    else pure next
  let s ← b.jump (← b.jump r) [
    ⟨"_20", .other "&_4"⟩,
    ⟨"_63", .use (.read "bald_layout_bin_names::section_disposition_in::{promoted_const#2}<'132, '133>" .other)⟩,
    ⟨"_21", .other "&(*_63)"⟩, ⟨"_19", .call policyEq [.move "_20" .other, .move "_21" .other]⟩]
  let test ← b.branch s [] "_19" warnings
  let t ← if warnings then do
      let get ← b.jump test [
        ⟨"_25", .other "&(*_2) with_metadata(read _2.metadata)"⟩,
        ⟨"_24", .call "core::slice::{[T]}::get" [.move "_25" .other,.int .usize 1]⟩]
      let eq ← b.jump get [
        ⟨"_23", .other "&_24"⟩,
        ⟨"_62", .use (.read "bald_layout_bin_names::section_disposition_in::{promoted_const#1}<'148, '149>" .other)⟩,
        ⟨"_26", .other "&(*_62)"⟩,
        ⟨"_22", .call "core::option::{impl core::cmp::PartialEq<core::option::Option<T>> for core::option::Option<T>}::eq"
          [.move "_23" .other,.move "_26" .other]⟩]
      b.branch eq [] "_22" (n[1]? == some 103)
    else pure test
  let u ← b.branch (← b.jump t) [
    ⟨"_37", .use (.copy "(*_1).sh_flags" .u64)⟩,
    ⟨"_38", .binary .or (.read "bald_elf_types::SHF_ALLOC" .u64) (.read "bald_elf_types::SHF_EXCLUDE" .u64)⟩,
    ⟨"_36", .binary .and (.move "_37" .u64) (.move "_38" .u64)⟩,
    ⟨"_35", .binary .eq (.move "_36" .u64) (.read "bald_elf_types::SHF_ALLOC" .u64)⟩]
    "_35" (flags &&& (2 ||| 0x80000000) == 2)
  let some block ← b.flow[u]? | none
  guard (block.ops == [.assign "_0" "bald_layout_bin_names::SectionDisposition::Placed {  }"])
  b.finish u [⟨"_0", .construct "bald_layout_bin_names::SectionDisposition<'178>" (some 0) []⟩]
  return true

def disposition (flags kind : Nat) := dispositionWith flags kind false []

theorem warnings_ok :
    dispositionWith 6 1 true [46,116,101,120,116] = some true ∧
    dispositionWith 3 1 true [46,100,97,116,97] = some true ∧
    dispositionWith 3 8 true [46,98,115,115] = some true := by decide +kernel

#print axioms warnings_ok

theorem keptGuards :
    ∀ row ∈ ([(6,1), (3,1), (3,8)] : List (Nat × Nat)),
      droppedFinal row.1 row.2 = some false ∧ discardBuildId row.2 = some false ∧
      disposition row.1 row.2 = some true := by
  simp
  decide +kernel

theorem outsideGuards :
    discardBuildId 7 = none ∧ droppedFinal 131 1 = none ∧
    disposition 0x80000003 1 = none ∧ disposition 1 1 = none := by
  decide +kernel

#print axioms keptGuards
#print axioms outsideGuards
end DriverPcItems
