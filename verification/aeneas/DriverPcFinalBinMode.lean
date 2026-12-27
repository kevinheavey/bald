import DriverPcFinalBinFlow
import Control_bald_layout_default_names
import Control_bald_layout_build_options

/-! Nonshared, non-relocatable GNU, no forced group allocation.
Both settings of merge_sections leave Gnu unchanged. With no Sections,
Option::filter returns None without invoking its predicate. -/
namespace DriverPcFinalBin
open Aeneas.Control Aeneas.Control.Data

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

open Control_bald_layout_default_names Control_bald_layout_build_options

def modeCalls : Path :=
  [
    (2,[⟨"_15", .use (.copy "(*_1).image.relocatable" .bool)⟩,
      ⟨"_16", .use (.copy "(*_1).dynamic.lld_exports" .bool)⟩,
      ⟨"_14", .call "bald_layout_default_names::{bald_layout_default_names::LinkMode}::new" [(.move "_15" .bool), (.move "_16" .bool)]⟩]),
    (3,[⟨"_17", .use (.copy "(*_1).image.shared" .bool)⟩,
      ⟨"_13", .call "bald_layout_default_names::{bald_layout_default_names::LinkMode}::with_shared"
        [(.move "_14" .other), (.move "_17" .bool)]⟩]),
    (4,[⟨"_18", .use (.copy "(*_1).sections.merge_sections" .bool)⟩,
      ⟨"_12", .call "bald_layout_default_names::{bald_layout_default_names::LinkMode}::with_merge_sections"
        [(.move "_13" .other), (.move "_18" .bool)]⟩]),
    (5,[⟨"_19", .use (.copy "(*_1).image.gold" .bool)⟩,
      ⟨"_11", .call "bald_layout_default_names::{bald_layout_default_names::LinkMode}::with_gold"
        [(.move "_12" .other), (.move "_19" .bool)]⟩]),
    (6,[⟨"_20", .use (.copy "(*_1).script.force_group_allocation" .bool)⟩,
      ⟨"_10", .call "bald_layout_default_names::{bald_layout_default_names::LinkMode}::with_group_allocation"
        [(.move "_11" .other), (.move "_20" .bool)]⟩]),
    (7,[⟨"_22", .use (.copy "(*_1).script.sections" .other)⟩,
      ⟨"_21", .call "bald_layout_build_options::gnu_merge::observed" (moves [22])⟩]),
    (8,[⟨"_9", .call "bald_layout_default_names::{bald_layout_default_names::LinkMode}::with_script_merge"
        [(.move "_10" .other), (.move "_21" .bool)]⟩])]

def observedRows : Path :=
  [
    (0,[⟨"_4", .use (.copy "_1" .other)⟩,
      ⟨"_5", .construct "bald_layout_build_options::gnu_merge::observed::{closure}<'206, '207>" none []⟩,
      ⟨"_3", .call "core::option::{core::option::Option<T>}::filter" (moves [4,5])⟩]),
    (1,[]),
    (26,[⟨"_0", .use (.bool false)⟩]),
    (27,[])]

def newRows : Path :=
  [
    (0,[⟨"_4", .use (.copy "_1" .bool)⟩,
      ⟨"_5", .use (.copy "_2" .bool)⟩,
      ⟨"_3", .construct "()<bool, bool>" none [(.move "_4" .bool), (.move "_5" .bool)]⟩]),
    (4,[]),
    (6,[⟨"_0", .construct "bald_layout_default_names::LinkMode" (some 0) []⟩]),
    (7,[])]

def sharedRows : Path :=
  [
    (0,[]),
    (1,[⟨"_3", .other "&shallow _1"⟩,
      ⟨"_5", .use (.copy "_2" .bool)⟩]),
    (3,[]),
    (9,[⟨"_0", .construct "bald_layout_default_names::LinkMode" (some 0) []⟩]),
    (34,[])]

def enableRows : Path :=
  [
    (0,[⟨"_3", .use (.copy "_2" .bool)⟩]),
    (6,[⟨"_5", .use (.copy "_2" .bool)⟩]),
    (12,[⟨"_0", .use (.copy "_1" .other)⟩]),
    (13,[]),
    (14,[])]

def disableRows : Path :=
  [
    (0,[⟨"_3", .use (.copy "_2" .bool)⟩]),
    (1,[]),
    (3,[⟨"_4", .use (.bool false)⟩]),
    (4,[]),
    (6,[⟨"_5", .use (.copy "_2" .bool)⟩]),
    (7,[]),
    (9,[⟨"_6", .use (.bool false)⟩]),
    (10,[]),
    (12,[⟨"_0", .use (.copy "_1" .other)⟩]),
    (13,[]),
    (14,[])]

def goldRows : Path :=
  [
    (0,[⟨"_3", .use (.copy "_2" .bool)⟩]),
    (6,[⟨"_0", .use (.copy "_1" .other)⟩]),
    (7,[])]

def groupRows : Path :=
  [
    (0,[⟨"_3", .use (.copy "_2" .bool)⟩]),
    (6,[⟨"_5", .use (.copy "_2" .bool)⟩]),
    (12,[⟨"_0", .use (.copy "_1" .other)⟩]),
    (13,[]),
    (14,[])]

def scriptModeRows : Path :=
  [
    (0,[⟨"_3", .use (.copy "_2" .bool)⟩]),
    (6,[⟨"_5", .use (.copy "_2" .bool)⟩]),
    (12,[⟨"_0", .use (.copy "_1" .other)⟩]),
    (13,[]),
    (14,[])]

def orphanRows : Path :=
  [
    (0,[]),
    (2,[⟨"_0", .use (.bool false)⟩]),
    (3,[])]

def gnu := tag "_1" "bald_layout_default_names::LinkMode::Gnu"

def modeBuilder :=
  verify (book fn_bin_options) data_fn_bin_options (some 9) modeCalls 2 [] &&
  accepts fn_new data_fn_new newRows 0
    [(.value "copy _3.0","false"),(.value "copy _3.1","false")] &&
  accepts fn_with_shared data_fn_with_shared sharedRows 0 [gnu,bit "_5" false] &&
  accepts fn_with_gold data_fn_with_gold goldRows 0 [bit "_3" false] &&
  accepts fn_with_group_allocation data_fn_with_group_allocation groupRows 0
    [bit "_3" false,bit "_5" false]

def mergeMode (on : Bool) :=
  accepts fn_with_merge_sections data_fn_with_merge_sections
    (if on then enableRows else disableRows) 0
    (if on then [bit "_3" true,bit "_5" true]
     else [bit "_3" false,gnu,bit "_4" false,bit "_5" false,gnu,bit "_6" false])

def boolAt (t : Table) (pc : Nat) (slot : String) : Option Bool := do
  let .use (.bool b) ← Data.at? t pc slot | none
  return b

def orderedOrphans (on : Bool) : Option Bool := do
  guard (modeBuilder && mergeMode on)
  guard (accepts fn_observed data_fn_observed observedRows 0 [opt "_3" false])
  let seen ← boolAt data_fn_observed 26 "_0"
  guard (accepts fn_with_script_merge data_fn_with_script_merge scriptModeRows 0
    [bit "_3" seen,bit "_5" seen])
  guard (accepts fn_script_merge data_fn_script_merge orphanRows 0 [gnu])
  boolAt data_fn_script_merge 2 "_0"

theorem builder : modeBuilder = true := by decide +kernel
theorem merge (on : Bool) : mergeMode on = true := by cases on <;> decide +kernel

theorem ordinaryMode (on : Bool) : orderedOrphans on = some false := by
  unfold orderedOrphans
  rw [builder,merge]
  decide +kernel

#print axioms ordinaryMode
end DriverPcFinalBin
