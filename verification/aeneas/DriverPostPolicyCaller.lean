import LinkEvaluate
import DriverPostPolicyControl
import Control_bald_elf_finish

/-! Selector for scripts/aeneas-control.sh
elf-finish +finish bald_elf_finish::finish_link_expanded

Two windows of finish_link_expanded. The input vector for version policy
is the one *after* successful CTF merge. Resume after resolution succeeds.
The intervening stages, including optional zero_to_bss, are outside these
windows. _153 is the new shared LinkArgs and _24 the vector local. -/
namespace DriverPostPolicy
open Aeneas.Control Aeneas.Control.Data Control_bald_elf_finish
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

-- Use Aeneas's original 16-block chunks directly, like Data.Table.
-- This avoids reducing the concatenation of every unwind block.
reach blocks0_0 blocks0_1 blocks0_2 blocks0_3 blocks0_27 blocks0_28
  from Control_bald_elf_finish in Control_bald_elf_finish

def block (pc : Nat) : Option Block := do
  let page ← match pc / 16 with
    | 0 => some blocks0_0
    | 1 => some blocks0_1
    | 2 => some blocks0_2
    | 3 => some blocks0_3
    | 27 => some blocks0_27
    | 28 => some blocks0_28
    | _ => none
  page[pc % 16]?.join

def caller := steps block data_fn_finish
def continued (s : String) : Test × String :=
  (.variant s, "core::ops::control_flow::ControlFlow::Continue")
def branch (s v : String) := call s
  "core::result::{impl core::ops::try_trait::Try for core::result::Result<T, E>}::branch" [v]
def deref (s v : String) := call s
  "alloc::vec::{impl core::ops::deref::Deref<[T]> for alloc::vec::Vec<T>}::deref" [v]
def mutSlice (s v : String) := call s
  "alloc::vec::{impl core::ops::deref::DerefMut<[T]> for alloc::vec::Vec<T>}::deref_mut" [v]
def borrow (s v : String) := put s ("&(*" ++ v ++ ") with_metadata(read " ++ v ++ ".metadata)")

theorem prepared :
    at? data_fn_finish 1 "_17" = some (.use (mov "_8.lazy_definitions")) ∧
    at? data_fn_finish 1 "_18" = some (.use (mov "_8.lazy_default_versions")) ∧
    at? data_fn_finish 1 "_24" = some (.use (mov "_8.files")) :=
  ⟨rfl,rfl,rfl⟩

theorem adjusted :
    caller 7 15 [bit "_92" false] = some ([
      put "_69" "&(*_1)", put "_70" "&(*_5)", put "_74" "&_24", put "_73" "&(*_74)",
      deref "_72" "_73", borrow "_71" "_72", put "_78" "&_27", put "_77" "&(*_78)",
      deref "_76" "_77", borrow "_75" "_76", copy "_79" "_38", put "_83" "&_16",
      put "_82" "&(*_83)", deref "_81" "_82", borrow "_80" "_81",
      call "_68" "bald_elf_provide_facts::adjusted" ["_69","_70","_71","_75","_79","_80"],
      put "_86" "&(*(*_5).common)", put "_90" "&_68", call "_89" (opt "as_ref") ["_90"],
      put "_91" "&(*(*_5).elf)", call "_88" (opt "unwrap_or") ["_89","_91"],
      put "_87" "&(*_88)", ⟨"_85", .construct "bald_args_elf::LinkArgs<'4891, '4892>" none
        [mov "_86",mov "_87"]⟩, put "_84" "&_85", copy "_92" "(*(*_84).elf).linking.ld_lld" .bool],
      some 22) := by kernel_rfl

theorem ctf :
    caller 6 22 [continued "_93"] = some ([
      put "_95" "&(*_2)", put "_99" "&mut _24", put "_98" "&mut (*_99)", mutSlice "_97" "_98",
      put "_96" "&two-phase-mut (*_97) with_metadata(read _97.metadata)",
      call "_94" "bald_elf_section_edits::ctf::merge" ["_95","_96"], branch "_93" "_94",
      copy "_102" "(_93 as variant core::ops::control_flow::ControlFlow::Continue)._0"], some 28) := by kernel_rfl

def versionSite : List Write :=
  [put "_106" "&(*_37)", put "_107" "&(*(*_84).elf)", put "_111" "&mut _24",
   put "_110" "&mut (*_111)", mutSlice "_109" "_110",
   put "_108" "&two-phase-mut (*_109) with_metadata(read _109.metadata)",
   call "_105" "bald_elf_partial_policy::version_exports" ["_106","_107","_108"],
   branch "_104" "_105",
   move "_114" "(_104 as variant core::ops::control_flow::ControlFlow::Continue)._0",
   move "_103" "_114", put "_117" "&_103", call "_116" (opt "as_ref") ["_117"],
   put "_119" "&(*(*_84).common)",
   ⟨"_118", .construct "bald_elf_finish::finish_link_expanded::{closure}<'5071, '5072, '5073, '5074, '5075, '5076, '5077, '5078, '5079, '5080, '5081, '5082, '5083, '5084>"
     none [mov "_119"]⟩,
   call "_115" (opt "map") ["_116","_118"], put "_122" "&_115",
   call "_121" (opt "as_ref") ["_122"], put "_123" "&(*_84)",
   call "_120" (opt "unwrap_or") ["_121","_123"]]

theorem version : caller 10 28 [continued "_104"] = some (versionSite, some 38) := by kernel_rfl

theorem pages :
    caller 13 38 [continued "_139"] = some ([
      put "_125" "&(*_1)", put "_129" "&_24", put "_128" "&(*_129)", deref "_127" "_128",
      borrow "_126" "_127", put "_133" "&_30.libraries", put "_132" "&(*_133)", deref "_131" "_132",
      borrow "_130" "_131", put "_135" "&mut _27", put "_134" "&two-phase-mut (*_135)",
      put "_137" "&mut _28", put "_136" "&two-phase-mut (*_137)",
      call "_124" "bald_elf_needed::bind_weak" ["_125","_126","_130","_134","_136"],
      put "_141" "&(*(*_120).elf)", put "_145" "&_24", put "_144" "&(*_145)", deref "_143" "_144",
      borrow "_142" "_143", put "_149" "&_27", put "_148" "&(*_149)", deref "_147" "_148",
      borrow "_146" "_147", call "_140" "bald_script_page_types::resolve" ["_141","_142","_146"],
      branch "_139" "_140", move "_152" "(_139 as variant core::ops::control_flow::ControlFlow::Continue)._0",
      move "_138" "_152", put "_155" "&(*(*_120).common)", put "_159" "&_138",
      call "_158" (opt "as_deref") ["_159"], put "_160" "&(*(*_120).elf)",
      call "_157" (opt "unwrap_or") ["_158","_160"], put "_156" "&(*_157)",
      ⟨"_154", .construct "bald_args_elf::LinkArgs<'5552, '5553>" none [mov "_155",mov "_156"]⟩,
      put "_153" "&_154", put "_162" "&(*(*_153).elf)", put "_163" "&(*_3)",
      call "_161" "bald_elf_diagnostics::script_warnings" ["_162","_163"]], some 51) := by kernel_rfl

#print axioms prepared
#print axioms adjusted
#print axioms ctf
#print axioms version
#print axioms pages
end DriverPostPolicy
