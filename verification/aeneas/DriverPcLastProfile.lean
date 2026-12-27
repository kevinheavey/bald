import DriverPcFinalBinVersion
import DriverPositiveExampleCommand
import Control_PcLast_bald_args_elf
import Control_PcLast_bald_args_state
import Control_PcLast_bald_args_parse_a
import Control_PcLast_bald_elf_link_options

/-! Script and ordering operands at the final bin options boundary.
The reference options have no section-ordering fields. Check their
Rust defaults, the two mutating cases of reporting::handle, and the
operand copies through the intervening records. As in FinalBinVersion,
the parser checks are local to those comparisons on the supplied words.
Dispatch, normalization, script execution, other field mutations and
the calls joining records are outside the projection. -/
namespace DriverPcLastProfile
open LinkReference LinkReference.Equivalence DriverPositiveExample DriverRouteEvidence.Witness

/-- Check the command, the scripts encountered while reading its two
objects, and the actual selected program. -/
theorem direct : j1.options.script = none ∧ src.scripts = #[] ∧
    PC.program.options.script = none ∧ j1.options.flavor = some .gnu ∧
    j1.kind = .executable :=
  ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl,by kernel_rfl,by kernel_rfl⟩

theorem noGiven : "--section-ordering-file" ∉ j1.given ∧ "--script" ∉ j1.given ∧
    "--force-group-allocation" ∉ j1.given := by decide +kernel

open Aeneas.Control Aeneas.Control.Data DriverPcFinalBin
open Control_bald_args_state Control_bald_args_parse_c Control_bald_args_build_elf
open Control_PcLast_bald_args_elf Control_PcLast_bald_args_state
open Control_PcLast_bald_args_parse_a Control_PcLast_bald_elf_link_options

private def reads (t : Table) (pc : Nat) (slot : String) (rhs : Rhs) :=
  decide (Data.at? t pc slot = some rhs)

private def moved (t : Table) (pc : Nat) (dst : String) (index : Nat)
    (src : String) (ty : Scalar := .other) :=
  decide (field t pc dst index = some (.move src ty))

/-- Rust Default::default for Option and bool at their actual struct slots. -/
def scriptDefaults : Option (Bool × Bool) := do
  guard (moved data_fn_default 24 "_0" 6 "_7" && moved data_fn_default 24 "_0" 16 "_17" .bool)
  let .call "core::option::{impl core::default::Default for core::option::Option<T>}::default" [] ←
    Data.at? data_fn_default 6 "_7" | none
  let .call "core::default::{impl core::default::Default for bool}::default" [] ←
    Data.at? data_fn_default 16 "_17" | none
  return ((default : Option Unit).isSome,default)

/-- ElfBuildStates.elf_layout.args goes through _18. The script map
wraps a present payload in Arc and preserves absence. -/
def buildCopies : Bool :=
  let t := data_fn_build_elf_args
  reads t 0 "_12" (.use (.move "_1.elf_layout" .other)) &&
  reads t 0 "_18" (.use (.move "_12.0" .other)) &&
  moved t 44 "_77" 12 "_18.section_ordering" &&
  moved t 44 "_77" 13 "_18.section_ordering_script" &&
  reads t 0 "_16" (.use (.move "_1.script" .other)) &&
  reads t 59 "_139" (.use (.move "_16.script_sections" .other)) &&
  reads t 59 "_138" (.call "core::option::{core::option::Option<T>}::map"
    [.move "_139" .other,.constant "const alloc::rcs::arc::{alloc::rcs::arc::Arc<T>}::new<bald_script_sections::Sections>"]) &&
  reads t 60 "_144" (.use (.copy "_16.force_group_allocation" .bool)) &&
  moved t 60 "_132" 4 "_138" && moved t 60 "_132" 9 "_144" .bool &&
  moved t 68 "_75" 1 "_77" && moved t 68 "_75" 5 "_132" &&
  reads t 74 "_0" (.construct "core::result::Result<bald_args_elf::ElfArgs, anyhow::Error>" (some 0) [.move "_75" .other])

/-- LayoutArgs slots 12 and 13 are carried through ElfLayoutState's
struct update. A default Vec is empty and a default Option is absent. -/
def orderDefaults : Option (Bool × Bool) := do
  guard (moved data_fn_init 39 "_0" 12 "_13" && moved data_fn_init 39 "_0" 13 "_14")
  let .call "alloc::vec::{impl core::default::Default for alloc::vec::Vec<T>}::default" [] ←
    Data.at? data_fn_init 12 "_13" | none
  let .call "core::option::{impl core::default::Default for core::option::Option<T>}::default" [] ←
    Data.at? data_fn_init 13 "_14" | none
  guard (reads data_fn_layout 1 "_3"
    (.call "bald_args_elf::{impl core::default::Default for bald_args_elf::LayoutArgs}::default" []))
  guard (moved data_fn_layout 2 "_1" 12 "_3.section_ordering" &&
    moved data_fn_layout 2 "_1" 13 "_3.section_ordering_script" &&
    moved data_fn_layout 5 "_0" 0 "_1")
  return ((default : List Unit).isEmpty,(default : Option Unit).isSome)

theorem start : scriptDefaults = some (false,false) ∧ orderDefaults = some (true,false) ∧
    buildCopies = true := by decide +kernel

/-- bb61 follows the linker-version comparisons at bb55 and bb57.
The only true edge enters the force_group_allocation write. -/
def groupTest : Bool :=
  verify (book fn_handle) data_fn_handle (some 64)
    [(61,[⟨"_11",.other "&(*_2) with_metadata(read _2.metadata)"⟩,
      ⟨"_214",.other "&bald_args_parse_c::handle::{promoted_const#13} with_metadata(const 24usize)"⟩,
      ⟨"_12",.call "core::str::traits::{impl core::cmp::PartialEq<str> for str}::eq"
        [.copy "_11" .other,.move "_214" .other]⟩]),(62,[])] 61 [bit "_12" false] &&
  reads data_fn_handle 63 "(*_4.script).force_group_allocation" (.use (.bool true))

theorem groupMiss : groupTest = true := by
  simp only [groupTest,fn_handle,book_append]
  decide +kernel

/-- At bb92 a 23-byte literal is tested for equality. On failure,
bb128 checks a 24-byte prefix. The two taken arms would call the
function writing both members of ElfLayoutState.args. -/
def orderTest : Bool :=
  verify (book fn_reporting) data_fn_reporting (some 149)
    [(92,[⟨"_12",.other "&(*_2) with_metadata(read _2.metadata)"⟩,
      ⟨"_557",.other "&bald_args_parse_a::reporting::handle::{promoted_const#32} with_metadata(const 23usize)"⟩,
      ⟨"_13",.call "core::str::traits::{impl core::cmp::PartialEq<str> for str}::eq"
        [.copy "_12" .other,.move "_557" .other]⟩]),(93,[]),
     (128,[⟨"_170",.other "&_2"⟩,
      ⟨"_10",.other "&shallow (*_2) with_metadata(read _2.metadata)"⟩,
      ⟨"_11",.other "&shallow _2"⟩,
      ⟨"_172",.other "&(*(*_170)) with_metadata(read (*_170).metadata)"⟩,
      ⟨"_548",.other "&bald_args_parse_a::reporting::handle::{promoted_const#23} with_metadata(const 24usize)"⟩,
      ⟨"_171",.call "core::str::{str}::starts_with" (moves [172,548])⟩]),(129,[])]
    92 [bit "_13" false,bit "_171" false] &&
  reads data_fn_reporting 98 "_164" (.other "&two-phase-mut (*_4.elf_layout)") &&
  reads data_fn_reporting 98 "_162" (.call "bald_args_parse_a::reporting::section_ordering" (moves [163,164,165])) &&
  reads data_fn_reporting 130 "_176" (.other "&two-phase-mut (*_4.elf_layout)") &&
  reads data_fn_reporting 132 "_174" (.call "bald_args_parse_a::reporting::section_ordering" (moves [175,176,177])) &&
  verify (book fn_ordering) data_fn_ordering (some 11)
    [(7,[⟨"_19",.use (.move "_4.lines" .other)⟩]),
     (8,[⟨"(*_2).0.section_ordering",mv 19⟩]),
     (9,[⟨"_20",.use (.move "_4.script" .other)⟩]),
     (10,[⟨"(*_2).0.section_ordering_script",mv 20⟩])] 7 []

theorem orderMiss : orderTest = true := by
  simp only [orderTest,fn_reporting,book_append]
  decide +kernel

/-- Borrow the lines as a slice, both optional scripts via as_deref,
then follow SymbolOptions and ScriptOptions into the returned Options.
The next copies into BinFinishOptions are checked by linkerVersion. -/
def linkCopies : Bool :=
  let t := data_fn_build
  reads t 1124 "_1337" (.other "&(*(*_6).elf).layout.section_ordering") &&
  reads t 1124 "_1336" (.other "&(*_1337)") &&
  reads t 1124 "_1335"
    (.call "alloc::vec::{impl core::ops::deref::Deref<[T]> for alloc::vec::Vec<T>}::deref" (moves [1336])) &&
  reads t 1125 "_1334" (.other "&(*_1335) with_metadata(read _1335.metadata)") &&
  reads t 1125 "_1339" (.other "&(*(*_6).elf).layout.section_ordering_script") &&
  reads t 1125 "_1338" (.call "core::option::{core::option::Option<T>}::as_deref" (moves [1339])) &&
  moved t 1131 "_1323" 4 "_1334" && moved t 1131 "_1323" 5 "_1338" &&
  reads t 1133 "_1373" (.other "&(*(*_6).elf).script.script_sections") &&
  reads t 1133 "_1372" (.call "core::option::{core::option::Option<T>}::as_deref" (moves [1373])) &&
  reads t 1134 "_1375" (.use (.copy "(*(*_6).elf).script.force_group_allocation" .bool)) &&
  moved t 1134 "_1362" 4 "_1372" && moved t 1134 "_1362" 6 "_1375" .bool &&
  reads t 1134 "_1383" (mv 1323) && reads t 1134 "_1384" (mv 1362) &&
  moved t 1134 "_1377" 5 "_1383" && moved t 1134 "_1377" 6 "_1384" &&
  reads t 1136 "_0"
    (.construct "core::result::Result<bald_layout_options::Options<'37632>, anyhow::Error>" (some 0) (moves [1377]))

theorem copies : linkCopies = true := by decide +kernel

/-- GNU short-circuits before the optimization and relocatable checks.
Read the stored value on that edge, with no choice of merge setting. -/
def mergeSections (lld : Bool) : Option Bool := do
  guard (verify (book fn_build) data_fn_build (some 1049)
    [(1044,[⟨"_1203",.use (.copy "(*(*_6).elf).layout.eh_frame_hdr_implied" .bool)⟩,
      ⟨"_1204",.use (.copy "(*(*_6).elf).layout.no_ld_generated_unwind_info" .bool)⟩,
      ⟨"_1205",.use (.copy "(*(*_6).elf).layout.content.zero_to_bss" .bool)⟩,
      ⟨"_1206",.use (.copy "(*(*_6).elf).layout.content.relocatable_merge_sections" .bool)⟩,
      ⟨"_1208",.use (.copy "(*(*_6).elf).linking.ld_lld" .bool)⟩]),
     (1048,[⟨"_1207",.use (.bool true)⟩])] 1044 [bit "_1208" lld])
  guard (moved data_fn_build 1050 "_1142" 23 "_1207" .bool &&
    reads data_fn_build 1134 "_1381" (mv 1142) && moved data_fn_build 1134 "_1377" 3 "_1381")
  boolAt data_fn_build 1048 "_1207"

private theorem mergeGnu : mergeSections false = some true := by
  simp only [mergeSections,fn_build,book_append]
  decide +kernel

private theorem mergeLld : mergeSections true = none := by
  simp only [mergeSections,fn_build,book_append]
  decide +kernel

/-- This projection accepts only words shorter than either ordering
spelling and the force-group switch. It rejects ambiguous lengths too.
The results are script presence, empty ordering lines, ordering fragment
presence, forced group allocation, and the linker-version bit. -/
def profile (argv : List String) (script : Bool) : Option (Bool × Bool × Bool × Bool × Bool) := do
  guard (argv.all fun w => w.utf8ByteSize < 23)
  guard (groupTest && orderTest)
  let (initial,force) ← scriptDefaults
  let (empty,fragment) ← orderDefaults
  guard (initial == script)
  guard (buildCopies && linkCopies)
  let version ← linkerVersion argv
  return (initial,empty,fragment,force,version)

theorem pc : profile args PC.program.options.script.isSome = some (false,true,false,false,false) := by
  unfold profile
  rw [direct.2.2.1,groupMiss,orderMiss,start.1,start.2.1,start.2.2,copies,version]
  rfl

theorem merge : mergeSections PC.program.options.lazy = some true ∧
    orderedOrphans true = some false := by
  have gnu : PC.program.options.lazy = false := by kernel_rfl
  rw [gnu]
  exact ⟨mergeGnu,ordinaryMode true⟩

theorem rejected :
    profile ["--section-ordering-file","order"] false = none ∧
    profile ["--section-ordering-file=x"] false = none ∧
    profile ["--force-group-allocation"] false = none ∧
    profile args true = none ∧ mergeSections true = none := by
  refine ⟨rfl,rfl,rfl,?_,?_⟩
  · unfold profile
    rw [groupMiss,orderMiss,start.1,start.2.1]
    rfl
  · exact mergeLld

#print axioms direct
#print axioms noGiven
#print axioms start
#print axioms groupMiss
#print axioms orderMiss
#print axioms copies
#print axioms pc
#print axioms merge
#print axioms rejected
end DriverPcLastProfile
