import DriverPcFinalBinActors
import DriverPcFinalBinEmpty
import DriverPcFinalBinOrigins
import DriverPcFinalBinVersion

/-! Normal, scriptless GNU cut. None from the checker denotes a path
outside this projection, never a Rust Err. At the cut _18 and _20
are empty, _1377 has no build id, RISC-V attributes or GNU property;
section ordering is empty and there is no ordering fragment. The
rebase_commons result does not affect an empty replay. External
assignment of option records and normal returns of shared borrows,
library calls and drops remain caller obligations. -/
namespace DriverPcFinalBin
open Aeneas.Control Aeneas.Control.Data

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

open Control_bald_layout_bin
open LinkReference.Equivalence.DriverRouteEvidence.Witness (args)

/-- The discriminant passed to Try comes from each actual return. -/
def succeeded (t : Table) (pc : Nat) : Bool :=
  match Data.at? t pc "_0" with
  | some (.construct _ (some 0) [_]) => true
  | _ => false

def planned := succeeded Control_bald_layout_script_merge.data_fn_plan 3
def replayed := succeeded Control_bald_layout_bin_script.data_fn_replay_all 6
def merged := succeeded Control_bald_layout_script_merge.data_fn_finish 33

theorem returnsOK : planned = true ∧ replayed = true ∧ merged = true := by decide +kernel

/-- All three return discriminants are read *after* validating the
producer paths. any, map and filter_map have no callback on empty
iterators. Pending is the Vec::new result at plan bb2, so enumerate
immediately returns None. done starts empty at finish bb1. -/
def observe (on : Bool) (argv : List String) : Option Answers := do
  let ordered ← orderedOrphans on
  let versionBit ← linkerVersion argv
  guard (!ordered)
  guard (orderPath true)
  guard (planPath false)
  guard ownPath
  guard (accepts Control_bald_layout_script_types.fn_init
    Control_bald_layout_script_types.data_fn_init emptyReplay 0 [])
  guard (replayPath false)
  guard (restorePath false)
  guard (finishPath false false)
  guard (accepts Control_bald_script_class_spill_types.fn_init
    Control_bald_script_class_spill_types.data_fn_init emptySpills 0 [])
  guard (auxPath true false)
  return [bit "_1398" false,bit "_1420" false,bit "_1450" false,
    opt "_13.section_ordering_script" false,opt "_13.script" false,
    branch "_1493" planned,bit "_1538" true,branch "_1544" replayed,
    bit "_1566" false,branch "_1596" merged,bit "_1615" true,
    bit "_1617" true,bit "_1652" versionBit]

theorem observations (on : Bool) :
    observe on args = some (choices false false) := by
  obtain ⟨a,b,c⟩ := returnsOK
  unfold observe
  rw [ordinaryMode,version,orderOK,planOK,ownOK,emptyReplayOK,replayOK,
    restoreOK,finishOK,emptySpillsOK,auxOK,a,b,c]
  rfl

/-- A proof-relevant boundary for each call site, reduced once.
Avoid expanding the full large CFG while transporting the result. -/
private theorem assemble {α β} (test : Option α) (check : α → Bool)
    (pull : Option β) (x : α) (y : β) (a : test = some x)
    (b : check x = true) (c : pull = some y) :
    (test.bind fun z => if check z then pull else none) = some y := by
  rw [a]
  simp [b,c]

def route (on : Bool) (argv : List String) : Option (List Origin) :=
  (observe on argv).bind fun tests =>
    if accepts fn_bin_finish data_fn_bin_finish tailRows 1029 tests then
      fields data_fn_bin_finish else none

theorem routed (on : Bool) : route on args = some sources :=
  assemble (observe on args) (accepts fn_bin_finish data_fn_bin_finish tailRows 1029)
    (fields data_fn_bin_finish) (choices false false) sources (observations on) tailPath returnSlots

#print axioms returnsOK
#print axioms observations
#print axioms routed
end DriverPcFinalBin
