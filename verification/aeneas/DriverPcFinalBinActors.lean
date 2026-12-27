import DriverPcFinalBinFlow
import Control_bald_layout_bin_hosted
import Control_bald_layout_bin_script
import Control_bald_layout_bin_section_order
import Control_bald_layout_script_merge

/-! Entire first-iteration paths, including the iterator after the
merge loop. replay_all always builds the linker-made table; that
shared borrow need not return an empty table. -/
namespace DriverPcFinalBin
open Aeneas.Control Aeneas.Control.Data

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

open Control_bald_layout_bin_hosted Control_bald_layout_bin_script
open Control_bald_layout_bin_section_order Control_bald_layout_script_merge

def planRows : Path :=
  [
    (0,[⟨"_10", .other "&_8.script"⟩,
      ⟨"_9", .call "core::option::{core::option::Option<T>}::is_none" (moves [10])⟩]),
    (1,[]),
    (2,[⟨"_11", .call "alloc::vec::{alloc::vec::Vec<T>}::new" []⟩]),
    (3,[⟨"_0", .construct "core::result::Result<alloc::vec::Vec<bald_layout_script_merge::PendingBlock<'95>>, anyhow::Error>" (some 0) (moves [11])⟩]),
    (4,[]),
    (7,[])]

def finishRows : Path :=
  [
    (0,[⟨"_9", .other "&_2"⟩,
      ⟨"_8", .call "alloc::vec::{alloc::vec::Vec<T>}::len" (moves [9])⟩]),
    (1,[⟨"_7", .call "alloc::vec::{alloc::vec::Vec<T>}::with_capacity" [(.move "_8" .usize)]⟩]),
    (2,[⟨"_13", mv 2⟩,
      ⟨"_12", .call "alloc::vec::{impl core::iter::traits::collect::IntoIterator<T, alloc::vec::into_iter::IntoIter<T, A>> for alloc::vec::Vec<T>}::into_iter"
        (moves [13])⟩]),
    (3,[⟨"_11", .call "core::iter::traits::iterator::Iterator::enumerate" (moves [12])⟩]),
    (4,[⟨"_10", .call "core::iter::traits::collect::{impl core::iter::traits::collect::IntoIterator<Clause0_Item, I> for I}::into_iter"
        (moves [11])⟩]),
    (5,[⟨"_14", mv 10⟩]),
    (6,[⟨"_17", .other "&mut _14"⟩,
      ⟨"_16", .other "&two-phase-mut (*_17)"⟩,
      ⟨"_15", .call "core::iter::adapters::enumerate::{impl core::iter::traits::iterator::Iterator<(usize, Clause0_Item)> for core::iter::adapters::enumerate::Enumerate<I>}::next"
        (moves [16])⟩])] ++
  blanks 7 4 ++
  [
    (11,[⟨"_140", .other "&_7"⟩,
      ⟨"_139", .call "alloc::vec::{impl core::ops::deref::Deref<[T]> for alloc::vec::Vec<T>}::deref"
        (moves [140])⟩]),
    (12,[⟨"_138", .other "&(*_139) with_metadata(read _139.metadata)"⟩,
      ⟨"_137", .call "core::slice::{[T]}::iter" (moves [138])⟩]),
    (13,[⟨"_136", .other "&two-phase-mut _137"⟩,
      ⟨"_141", .construct "bald_layout_script_merge::finish::{closure#3}<'811, '812, '813, '814, '815, '816>" none
        []⟩,
      ⟨"_135", .call "core::slice::iter::{impl core::iter::traits::iterator::Iterator<&'a T> for core::slice::iter::Iter<'a, T>}::any"
        (moves [136,141])⟩]),
    (14,[]),
    (32,[]),
    (33,[⟨"_148", mv 7⟩,
      ⟨"_0", .construct "core::result::Result<alloc::vec::Vec<bald_layout_script_types::ScriptMergeBlock>, anyhow::Error>" (some 0) (moves [148])⟩]),
    (34,[]),
    (35,[]),
    (162,[])]

def hostsRows : Path :=
  [
    (0,[⟨"_4", .other "&(*_2) with_metadata(read _2.metadata)"⟩,
      ⟨"_3", .call "core::slice::{[T]}::iter" (moves [4])⟩]),
    (1,[⟨"_6", .other "&(*_1)"⟩,
      ⟨"_5", .construct "bald_layout_bin_hosted::own_hosts::{closure}<'26, '27, '28>" none (moves [6])⟩,
      ⟨"_0", .call "core::iter::traits::iterator::Iterator::filter_map" (moves [3,5])⟩]),
    (2,[])]

def ownRows : Path :=
  [
    (0,[⟨"_5", .other "&(*_1)"⟩,
      ⟨"_6", .other "&(*_2) with_metadata(read _2.metadata)"⟩,
      ⟨"_4", .call "bald_layout_bin_hosted::own_hosts" (moves [5,6])⟩]),
    (1,[⟨"_8", .other "&(*_1)"⟩,
      ⟨"_7", .construct "bald_layout_bin_hosted::own_contents::{closure}<'43, '44, '45>" none (moves [8])⟩,
      ⟨"_3", .call "core::iter::traits::iterator::Iterator::map" (moves [4,7])⟩]),
    (2,[⟨"_0", .call "core::iter::traits::iterator::Iterator::collect" (moves [3])⟩]),
    (3,[])]

def restoreRows : Path :=
  [
    (0,[⟨"_4", mv 2⟩,
      ⟨"_3", .call "alloc::vec::{impl core::iter::traits::collect::IntoIterator<T, alloc::vec::into_iter::IntoIter<T, A>> for alloc::vec::Vec<T>}::into_iter"
        (moves [4])⟩]),
    (1,[⟨"_5", mv 3⟩]),
    (2,[⟨"_8", .other "&mut _5"⟩,
      ⟨"_7", .other "&two-phase-mut (*_8)"⟩,
      ⟨"_6", .call "alloc::vec::into_iter::{impl core::iter::traits::iterator::Iterator<T> for alloc::vec::into_iter::IntoIter<T, A>}::next"
        (moves [7])⟩]),
    (3,[]),
    (4,[⟨"_0", .construct "()" none []⟩]),
    (5,[]),
    (6,[]),
    (7,[])]

-- Overflow checks allocate one extra temporary in the skipped loop body.
def replayRows (temp : Nat) : Path :=
  [
    (0,[⟨"_6", .call "bald_layout_script_types::{impl core::default::Default for bald_layout_script_types::ReplayOut}::default"
        []⟩]),
    (1,[⟨"_8", .other "&(*_2) with_metadata(read _2.metadata)"⟩,
      ⟨"_7", .call "bald_layout_bin_script::linker_made" (moves [8])⟩]),
    (2,[⟨"_10", .use (.copy "_1" .other)⟩,
      ⟨"_9", .call "core::slice::iter::{impl core::iter::traits::collect::IntoIterator<&'a T, core::slice::iter::Iter<'a, T>> for &'a [T]}::into_iter"
        (moves [10])⟩]),
    (3,[⟨"_11", mv 9⟩]),
    (4,[⟨"_14", .other "&mut _11"⟩,
      ⟨"_13", .other "&two-phase-mut (*_14)"⟩,
      ⟨"_12", .call "core::slice::iter::{impl core::iter::traits::iterator::Iterator<&'a T> for core::slice::iter::Iter<'a, T>}::next"
        (moves [13])⟩]),
    (5,[]),
    (6,[⟨"_" ++ toString temp, mv 6⟩,
      ⟨"_0", .construct "core::result::Result<bald_layout_script_types::ReplayOut, anyhow::Error>" (some 0) (moves [temp])⟩]),
    (7,[]),
    (8,[]),
    (9,[]),
    (45,[])]

def applyRows : Path :=
  [
    (0,[⟨"_5", .other "&(*_2) with_metadata(read _2.metadata)"⟩,
      ⟨"_4", .call "core::slice::{[T]}::is_empty" (moves [5])⟩]),
    (1,[]),
    (2,[⟨"_0", .construct "()" none []⟩]),
    (10,[])]

/-- The abstractions of iter/filter_map/map/collect and enumerate
below only track emptiness. Neither map closure runs on []. -/
def orderPath (empty : Bool) :=
  accepts fn_apply data_fn_apply applyRows 0 [bit "_4" empty]

def planPath (script : Bool) :=
  accepts fn_plan data_fn_plan planRows 0 [bit "_9" (!script)]

def ownPath :=
  accepts fn_own_hosts data_fn_own_hosts hostsRows 0 [] &&
  accepts fn_own_contents data_fn_own_contents ownRows 0 []

def restorePath (more : Bool) :=
  accepts fn_restore_own data_fn_restore_own restoreRows 0 [opt "_6" more]

def replayPath (more : Bool) :=
  accepts fn_replay_all data_fn_replay_all (replayRows 64) 0 [opt "_12" more] ||
  accepts fn_replay_all data_fn_replay_all (replayRows 63) 0 [opt "_12" more]

def finishPath (more hasGroup : Bool) :=
  accepts fn_finish data_fn_finish finishRows 0 [opt "_15" more,bit "_135" hasGroup]

theorem orderOK : orderPath true = true := by decide +kernel
theorem planOK : planPath false = true := by decide +kernel
theorem ownOK : ownPath = true := by decide +kernel
theorem restoreOK : restorePath false = true := by decide +kernel
theorem replayOK : replayPath false = true := by decide +kernel
theorem finishOK : finishPath false false = true := by decide +kernel

#print axioms orderOK
#print axioms planOK
#print axioms ownOK
#print axioms restoreOK
#print axioms replayOK
#print axioms finishOK
end DriverPcFinalBin
