import DriverPostMaterial
import DriverPostPolicyControl
import LinkEvaluate
import Control_bald_elf_prepare
import Control_bald_link_lto_plugin

/-! Normal ULLBC windows of prepare_link_expanded. The input scan starts
at the raw vector after copy_needed. The no-IR path takes the successful
finish_empty_assembly edge. Archive preparation and early::record run
between windows, on a different value than the local _134. -/
namespace DriverPostMaterial
open Aeneas Aeneas.Std Result Aeneas.Control Aeneas.Control.Data DriverPostPolicy
open Control_bald_elf_prepare Control_bald_link_lto_plugin bald_symbol_insertion_names
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

reach blocks0_4 blocks0_5 blocks0_6 blocks0_7 blocks0_9 blocks0_10 blocks0_11 blocks0_12
  blocks0_15 blocks0_33 blocks0_34
  blocks0_51 blocks0_64 blocks0_65 from Control_bald_elf_prepare in Control_bald_elf_prepare

private def prepareBlock (pc : Nat) : Option Block := do
  let page ← match pc / 16 with
    | 4 => some blocks0_4
    | 5 => some blocks0_5
    | 6 => some blocks0_6
    | 7 => some blocks0_7
    | 9 => some blocks0_9
    | 10 => some blocks0_10
    | 11 => some blocks0_11
    | 12 => some blocks0_12
    | 15 => some blocks0_15
    | 33 => some blocks0_33
    | 34 => some blocks0_34
    | 51 => some blocks0_51
    | 64 => some blocks0_64
    | 65 => some blocks0_65
    | _ => none
  page[pc % 16]?.join

def prepareSteps := steps prepareBlock data_fn_prepare

def defaultCall := "bald_symbol_insertion_names::{impl core::default::Default for bald_symbol_insertion_names::Insertions<'a>}::default"

theorem gnuSource :
    at? data_fn_prepare 19 "_39" = some (.other "&(*(*_5).elf).linking") ∧
    prepareSteps 2 75 [bit "_135" false] =
      some ([copy "_135" "(*_39).ld_lld" .bool, call "_134" defaultCall []], some 81) :=
  ⟨by kernel_rfl, by kernel_rfl⟩

def present (s : String) : Test × String := (.variant s, "core::option::Option::Some")
private def nextRaw : List Write :=
  [put "_226" "&mut _222", put "_225" "&two-phase-mut (*_226)",
   call "_224" "core::slice::iter::{impl core::iter::traits::iterator::Iterator<&'a T> for core::slice::iter::Iter<'a, T>}::next" ["_225"]]

/-- Two ordinary objects from the iterator leave has_original_ir false. -/
theorem objects :
    prepareSteps 5 107 [] = some ([
      call "_219" "alloc::vec::{alloc::vec::Vec<T>}::new" [],
      ⟨"_218", .construct "()<alloc::vec::Vec<&'10190 bald_dynamic::SharedObject<'10191>>, bool, bool>"
        none [mov "_219",.bool false,.bool false]⟩,
      move "_215" "_218.0", copy "_216" "_218.1" .bool, copy "_217" "_218.2" .bool,
      put "_221" "&_203",
      call "_220" "alloc::vec::{impl core::iter::traits::collect::IntoIterator<&'a T, core::slice::iter::Iter<'a, T>> for &'a alloc::vec::Vec<T>}::into_iter" ["_221"],
      move "_222" "_220"], some 112) ∧
    prepareSteps 12 112 ((List.replicate 2 [present "_224", (.variant "(*_227)",
      "bald_input_types::RawInput::Object")]).flatten ++ [absent "_224"]) =
      some ((List.replicate 2 (nextRaw ++
        [copy "_227" "(_224 as variant core::option::Option::Some)._0", ⟨"_223", .construct "()" none []⟩])).flatten ++
          nextRaw, some 114) := ⟨by kernel_rfl, by kernel_rfl⟩

def continueTest (s : String) : Test × String :=
  (.variant s, "core::ops::control_flow::ControlFlow::Continue")

def objectsCall := "bald_link_lto_plugin::generated::{impl core::default::Default for bald_link_lto_plugin::generated::Objects<'link>}::default"

/-- At the no-IR switch, plugin_opts is passed to finish_empty_assembly.
The fifth field of the success aggregate then becomes _398. -/
theorem noIR :
    prepareSteps 6 253 [bit "_401" false, continueTest "_705"] = some ([
      copy "_401" "_216" .bool, put "_710" "&(*(*_5).elf).linking.plugin_opts", put "_709" "&(*_710)",
      call "_708" "alloc::vec::{impl core::ops::deref::Deref<[T]> for alloc::vec::Vec<T>}::deref" ["_709"],
      put "_707" "&(*_708) with_metadata(read _708.metadata)",
      call "_706" "bald_link_lto_plugin::finish_empty_assembly" ["_707"],
      call "_705" "core::result::{impl core::ops::try_trait::Try for core::result::Result<T, E>}::branch" ["_706"],
      copy "_713" "(_705 as variant core::ops::control_flow::ControlFlow::Continue)._0"], some 539) ∧
    at? data_fn_prepare 540 "_718" = some (.call objectsCall []) ∧
    at? data_fn_prepare 542 "_400" = some (.construct "bald_link_lto::RunOutput<'27018>" none
      (["_714","_715","_716","_717","_718","_719"].map mov)) ∧
    at? data_fn_prepare 549 "_398" = some (.use (mov "_400.lto_objects")) ∧
    prepareSteps 1 557 [absent "(*_742)"] = some ([put "_742" "&_398.metadata"], some 566) :=
  ⟨by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl⟩

/-- Select the second numbering only for the wrapping member increment. -/
private def afterCount (i : Nat) : String :=
  match at? data_fn_prepare 942 "_1062" with
  | some (.use (.move "_1072" .usize)) => "_" ++ toString i
  | some (.binary (.add .wrap) (.copy "_1062" .usize) (.int .usize 1)) => "_" ++ toString (i-1)
  | _ => ""

/-- With fat LTO disabled and no LLVM plugin, the only rescan of the
IR flag is skipped. The only mutable borrow of _134 is on metadata Some. -/
theorem bypass :
    (prepareSteps 10 149 [bit "_266" false, bit "_267" false, bit "_268" false]).bind Prod.snd = some 182 ∧
    at? data_fn_prepare 149 "_266" = some (.use (.copy "(*_39).fat_lto_objects" .bool)) ∧
    at? data_fn_prepare 150 "_267" = some (.use (.copy "(*_39).ld_lld" .bool)) ∧
    at? data_fn_prepare 156 "_268" = some (.call "core::iter::traits::iterator::Iterator::any"
      [mov "_269",mov "_279"]) ∧
    at? data_fn_prepare 558 "_745" = some (.other "&two-phase-mut _134") ∧
    at? data_fn_prepare 559 "_744" = some (.call
      "bald_symbol_insertion_names::deferred::{bald_symbol_insertion_names::Insertions<'a>}::complete"
      [mov "_745",mov "_746"]) :=
  ⟨by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl⟩

private def lineTest : List Write :=
  [put "_301" "&_251.line",
   call "_300" "std::collections::hash::map::{std::collections::hash::map::HashMap<K, V, S, A>}::is_empty" ["_301"]]

/-- After bypassing fat extraction, an empty dependency line skips
annotation. Otherwise the original IR bit selects the annotator.
Check the native call's mutable raw slice and shared needed argument. -/
theorem annotation :
    prepareSteps 3 182 [bit "_300" true] = some (lineTest, some 193) ∧
    prepareSteps 7 182 [bit "_300" false, bit "_302" false] = some (lineTest ++ [
      copy "_302" "_216" .bool, put "_312" "&(*_1)", put "_316" "&mut _203", put "_315" "&mut (*_316)",
      call "_314" "alloc::vec::{impl core::ops::deref::DerefMut<[T]> for alloc::vec::Vec<T>}::deref_mut" ["_315"],
      put "_313" "&two-phase-mut (*_314) with_metadata(read _314.metadata)",
      put "_318" "&_251", put "_317" "&(*_318)",
      call "_311" "bald_elf_extraction_dependencies::annotate_native" ["_312","_313","_317"]], some 193) ∧
    (prepareSteps 7 182 [bit "_300" false, bit "_302" true]).bind Prod.snd = some 193 ∧
    at? data_fn_prepare 187 "_303" = some (.call "bald_elf_extraction_dependencies::annotate"
      [mov "_304",mov "_305",mov "_309"]) ∧
    at? data_fn_prepare 193 "_319" = some (.use (.copy "_216" .bool)) :=
  ⟨by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl⟩

/-- Follow the local moved into the first field of PreparedLink. The
caller audit checks the printed field name at 821. The typed
operands give the data flow. Check that secure_gateway_veneers takes this very value. -/
def insertionSource (t : Table) : Option Arg := do
  let s := afterCount
  let dest := s 1188
  let .construct _ none (.move first .other :: _) ← at? t 821 dest | none
  let .use src ← at? t 821 first | none
  let .call "bald_elf_prepare::secure_gateway_veneers" args ← at? t 826 (s 1184) | none
  guard (args == [mov (s 1185), mov (s 1186), mov (s 1187), mov dest])
  return src

theorem assembled :
    insertionSource data_fn_prepare = some (mov "_134") ∧
    (prepareSteps 7 821 []).bind Prod.snd = some 828 ∧
    at? data_fn_prepare 827 "_0" = some (.call "core::result::{core::result::Result<T, E>}::and_then"
      [mov (afterCount 1184),mov (afterCount 1194)]) :=
  ⟨by kernel_rfl, by kernel_rfl, by kernel_rfl⟩

/-- At the veneer call only prepared.files is borrowed mutably. The
GNU final-link path with append returning Ok(false) returns that same
record, including the insertion field. -/
theorem secureNoAppend :
    walk fn_secure data_fn_secure 15 0 [bit "_5" false, bit "_7" false, continueTest "_10", bit "_9" false] =
      some ([copy "_6" "(*(*_3).elf).output_kind",
        call "_5" "bald_args_elf::{bald_args_elf::OutputKind}::is_relocatable" ["_6"],
        copy "_7" "(*(*_3).elf).linking.ld_lld" .bool, put "_12" "&(*_1)", put "_15" "&(*_2)",
        call "_14" "bald_input_load::{bald_input_load::InputContext<'a>}::storage" ["_15"],
        put "_13" "&(*_14)", put "_17" "&(*(*_3).elf).linking.in_implib", call "_16" (opt "as_deref") ["_17"],
        put "_19" "&mut _4.files", put "_18" "&two-phase-mut (*_19)",
        call "_11" "bald_arm_cmse::append" ["_12","_13","_16","_18"],
        call "_10" "core::result::{impl core::ops::try_trait::Try for core::result::Result<T, E>}::branch" ["_11"],
        copy "_22" "(_10 as variant core::ops::control_flow::ControlFlow::Continue)._0" .bool,
        copy "_9" "_22" .bool, move "_23" "_4",
        ⟨"_0", .construct "core::result::Result<bald_elf_driver_state::PreparedLink<'94>, anyhow::Error>"
          (some 0) [mov "_23"]⟩], none) := by kernel_rfl

private def resumeInputs : List Write :=
  [put "_9" "&_1.files",
   call "_8" "alloc::vec::{impl core::ops::deref::Deref<[T]> for alloc::vec::Vec<T>}::deref" ["_9"],
   put "_7" "&(*_8) with_metadata(read _8.metadata)", call "_6" "core::slice::{[T]}::iter" ["_7"],
   put "_5" "&two-phase-mut _6",
   ⟨"_10", .construct "bald_elf_prepare::resume_output_preparation::{closure}<'175, '176, '177, '178, '179, '180, '181>" none []⟩,
   call "_4" "core::slice::iter::{impl core::iter::traits::iterator::Iterator<&'a T> for core::slice::iter::Iter<'a, T>}::find" ["_5","_10"],
   ⟨"_11", .construct "bald_elf_prepare::resume_output_preparation::{closure#1}<'308, '309, '310, '311, '312, '313, '314>" none []⟩,
   call "_3" (opt "is_some_and") ["_4","_11"], put "_23" "&_1.files",
   call "_22" "alloc::vec::{impl core::iter::traits::collect::IntoIterator<&'a T, core::slice::iter::Iter<'a, T>> for &'a alloc::vec::Vec<T>}::into_iter" ["_23"],
   move "_24" "_22"]

private def resumeNext : List Write :=
  [put "_27" "&mut _24", put "_26" "&two-phase-mut (*_27)",
   call "_25" "core::slice::iter::{impl core::iter::traits::iterator::Iterator<&'a T> for core::slice::iter::Iter<'a, T>}::next" ["_26"]]

private def resumeOne : List Write :=
  resumeNext ++ [copy "_28" "(_25 as variant core::option::Option::Some)._0",
    copy "_29" "(*(*_2).elf).layout.xosegment" .bool]

/-- No SPARC validation, two files, xosegment off, no prepopulation.
The record's only borrows are of files and layout_prepopulate,
both shared. -/
theorem resumePair :
    walk fn_resume data_fn_resume 4 26 [present "_25",bit "_29" false] = some (resumeOne, some 26) ∧
    walk fn_resume data_fn_resume 23 0 [bit "_3" false, present "_25",bit "_29" false,
      present "_25",bit "_29" false,absent "_25",absent "(*_39)"] =
      some (resumeInputs ++ resumeOne ++ resumeOne ++ resumeNext ++
        [put "_39" "&_1.layout_prepopulate", move "_43" "_1",
        ⟨"_0", .construct "core::result::Result<bald_elf_driver_state::PreparedLink<'568>, anyhow::Error>"
          (some 0) [mov "_43"]⟩], none) := ⟨by kernel_rfl, by kernel_rfl⟩

/-- Resolve the default call selected in the no-IR branch by its
extracted callee name. The metadata type is arbitrary. -/
def metadataTag (M : Type) : Option String := do
  guard ((prepareSteps 24 253 [bit "_401" false, continueTest "_705"]).bind Prod.snd == some 557)
  let .use (.move "_400.lto_objects" .other) ← at? data_fn_prepare 549 "_398" | none
  let .construct _ none [_,_,_,_,.move objects .other,_] ← at? data_fn_prepare 542 "_400" | none
  let .call method [] ← at? data_fn_prepare 540 objects | none
  let p ← Control_bald_link_lto_plugin.programs.lookup method
  let ([start,count,field,record], none) ← walk p data_fn_objectsDefault 5 0 [] | none
  let zero := "core::default::{impl core::default::Default for usize}::default"
  guard (start == call "_1" zero [] && count == call "_2" zero [])
  let .construct "bald_link_lto_plugin::generated::Objects<'9>" none
    [.move "_1" .usize,.move "_2" .usize,.move source .other] := record.value | none
  guard (record.place == "_0" && field == call source
    "core::option::{impl core::default::Default for core::option::Option<T>}::default" [])
  let .ok o := (core.option.Option.Insts.CoreDefaultDefault.default M).match | none
  return if o.isSome then "core::option::Option::Some" else "core::option::Option::None"

theorem objectsMetadata (M : Type) :
    metadataTag M = some "core::option::Option::None" := by
  have route : (prepareSteps 24 253 [bit "_401" false, continueTest "_705"]).bind Prod.snd = some 557 :=
    by kernel_rfl
  unfold metadataTag
  rw [route, noIR.2.2.2.1, noIR.2.2.1]
  rfl

variable {σ : Type} [Foreign σ]

/-- Interpret the selected call on the GNU branch. Require the same
receiver to be moved into PreparedLink, and the None edge to go around
the only mutable borrow. Reject other destinations and dispatches. -/
def preparedNames (lld : Bool) : Option (Result (Insertions (σ := σ))) := do
  let ([read, make], some 81) ← prepareSteps 2 75 [bit "_135" lld] | none
  guard (read == copy "_135" "(*_39).ld_lld" .bool && make.value == .call defaultCall [])
  let .move localName .other ← insertionSource data_fn_prepare | none
  guard (localName == make.place)
  let tag ← metadataTag σ
  let ([w], some 566) ← prepareSteps 1 557 [(.variant "(*_742)",tag)] | none
  guard (w == put "_742" "&_398.metadata")
  return Insertions.Insts.CoreDefaultDefault.default

theorem prepareGNU : preparedNames (σ := σ) false = some (ok initial) := by
  unfold preparedNames
  rw [gnuSource.2, assembled.1, objectsMetadata]
  exact congrArg some (empty (σ := σ)).1

private def oldField : Table :=
  data_fn_prepare.withRow 821 (((data_fn_prepare.row? 821).getD []).map fun w =>
    if w.place == afterCount 1193 then move w.place (afterCount 1078 ++ ".lld_symbol_names") else w)

/-- LLD with observable ranks calls capture. Metadata Some takes the
complete edge. Reusing the old field still constructs a valid aggregate
but fails to source its insertions from the GNU default. -/
theorem prepareAlternatives :
    preparedNames (σ := σ) true = none ∧
    (prepareSteps 5 75 [bit "_135" true,bit "_136" true]).bind Prod.snd = some 81 ∧
    at? data_fn_prepare 78 "_134" = some (.call "bald_symbol_insertion_names::deferred::capture"
      [mov "_137",mov "_138",mov "_140"]) ∧
    prepareSteps 1 557 [present "(*_742)"] = some ([put "_742" "&_398.metadata"], some 558) ∧
    insertionSource oldField = some (mov (afterCount 1078 ++ ".lld_symbol_names")) ∧
    insertionSource oldField ≠ some (mov "_134") :=
  ⟨by rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by decide +kernel⟩

#print axioms gnuSource
#print axioms objects
#print axioms noIR
#print axioms bypass
#print axioms annotation
#print axioms assembled
#print axioms secureNoAppend
#print axioms resumePair
#print axioms objectsMetadata
#print axioms prepareGNU
#print axioms prepareAlternatives
end DriverPostMaterial
