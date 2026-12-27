import DriverPcFinalBinFlow
import Control_bald_layout_script_types
import Control_bald_script_class_spill_types
import Control_FinalAux

/-! ReplayOut and ClassSpills derived defaults, then the cold ScriptAux
side tables. set_dots on a new auxiliary with empty dots does not
allocate the box. -/
namespace DriverPcFinalBin
open Aeneas.Control Aeneas.Control.Data

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

open Control_FinalAux

def emptyReplay : Path :=
  [
    (0,[⟨"_1", .call "core::option::{impl core::default::Default for core::option::Option<T>}::default"
        []⟩]),
    (1,[⟨"_2", .call "alloc::vec::{impl core::default::Default for alloc::vec::Vec<T>}::default"
        []⟩]),
    (2,[⟨"_3", .call "alloc::vec::{impl core::default::Default for alloc::vec::Vec<T>}::default"
        []⟩]),
    (3,[⟨"_4", .call "alloc::vec::{impl core::default::Default for alloc::vec::Vec<T>}::default"
        []⟩]),
    (4,[⟨"_5", .call "alloc::vec::{impl core::default::Default for alloc::vec::Vec<T>}::default"
        []⟩]),
    (5,[⟨"_6", .call "core::option::{impl core::default::Default for core::option::Option<T>}::default"
        []⟩]),
    (6,[⟨"_7", .call "alloc::vec::{impl core::default::Default for alloc::vec::Vec<T>}::default"
        []⟩]),
    (7,[⟨"_8", .call "core::default::{impl core::default::Default for u64}::default" []⟩]),
    (8,[⟨"_9", .call "alloc::vec::{impl core::default::Default for alloc::vec::Vec<T>}::default"
        []⟩]),
    (9,[⟨"_10", .call "core::default::{impl core::default::Default for u64}::default" []⟩]),
    (10,[⟨"_0", .construct "bald_layout_script_types::ReplayOut" none [(.move "_1" .other), (.move "_2" .other), (.move "_3" .other), (.move "_4" .other), (.move "_5" .other), (.move "_6" .other), (.move "_7" .other), (.move "_8" .u64), (.move "_9" .other), (.move "_10" .u64)]⟩])] ++
  blanks 11 6

def emptySpills : Path :=
  [
    (0,[⟨"_1", .call "alloc::vec::{impl core::default::Default for alloc::vec::Vec<T>}::default"
        []⟩]),
    (1,[⟨"_2", .call "core::default::{impl core::default::Default for bool}::default" []⟩]),
    (2,[⟨"_0", .construct "bald_script_class_spill_types::ClassSpills" none [(.move "_1" .other), (.move "_2" .bool)]⟩]),
    (3,[])]

def newAux : Path :=
  [
    (0,[⟨"_1", .call "core::option::{impl core::default::Default for core::option::Option<T>}::default"
        []⟩]),
    (1,[⟨"_0", .construct "bald_layout_bin_types::ScriptAux" none (moves [1])⟩]),
    (2,[])]

def setDots : Path :=
  [
    (0,[⟨"_4", .other "&_2"⟩,
      ⟨"_3", .call "alloc::vec::{alloc::vec::Vec<T>}::is_empty" (moves [4])⟩]),
    (1,[]),
    (2,[⟨"_6", .other "&(*_1)._0"⟩,
      ⟨"_5", .call "core::option::{core::option::Option<T>}::is_some" (moves [6])⟩]),
    (3,[]),
    (5,[⟨"_0", .construct "()" none []⟩]),
    (11,[]),
    (12,[])]

def convert : Path :=
  [
    (0,[⟨"_2", .call "bald_layout_bin_types::{impl core::default::Default for bald_layout_bin_types::ScriptAux}::default"
        []⟩]),
    (1,[⟨"_4", .other "&two-phase-mut _2"⟩,
      ⟨"_5", mv 1⟩,
      ⟨"_3", .call "bald_layout_bin_types::{bald_layout_bin_types::ScriptAux}::set_dots" (moves [4,5])⟩]),
    (2,[⟨"_0", mv 2⟩]),
    (3,[]),
    (4,[])]

theorem emptyReplayOK :
    accepts Control_bald_layout_script_types.fn_init
      Control_bald_layout_script_types.data_fn_init emptyReplay 0 [] = true := by decide +kernel
theorem emptySpillsOK :
    accepts Control_bald_script_class_spill_types.fn_init
      Control_bald_script_class_spill_types.data_fn_init emptySpills 0 [] = true := by decide +kernel

def auxPath (empty allocated : Bool) :=
  accepts fn_init data_fn_init newAux 0 [] &&
  accepts fn_dots data_fn_dots setDots 0 [bit "_3" empty,bit "_5" allocated] &&
  accepts fn_aux data_fn_aux convert 0 []

theorem auxOK : auxPath true false = true := by decide +kernel

#print axioms emptyReplayOK
#print axioms emptySpillsOK
#print axioms auxOK
end DriverPcFinalBin
