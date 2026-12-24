import LinkBuilderSectionCalls
import Control_bald_input_cache_patch

/-! The loop advances each cursor once. Only drifted sections request
hash offsets. A missing placement issues a hash refresh alone. A
placed restore without deletions and with equal job length marks that
section and pushes exactly one constructed output. -/
namespace LinkPatch.Builder.Iteration
open Mutation Control_bald_input_cache_patch

def program : Code := ⟨fn_build,data_fn_build⟩

def loop : Env V :=
  [("_3",.data),("_6",.old),("_9",.blob),("_16",.fp),("_65",.origin),
   ("_69",.output),("_70",.drifted),("_75",.flags),("_82",.parallel),("_96",.cursor)]
def active : Env V :=
  [("_100",.index),("_101",.sec),("_102",.windows),("_109",.id),("_111",.check)] ++ loop

def sized := Aeneas.Control.Exit.switch (.variant "_111")
  [("bald_input_fingerprint::SectionCheck::Hashed",626),
   ("bald_input_fingerprint::SectionCheck::Output",626)] (some 627)

def edit (name : String) (yes no : Nat) :=
  Aeneas.Control.Exit.switch (.variant "_133")
    [("bald_input_cache_patch::Edit::" ++ name,yes)] (some no)

def denied (c : Code) (s : State V) (pc : Nat) (events : List V) : Option Unit := do
  let a ← machine.path c s pc 968 (.jump 980)
  let b ← machine.path c a 980 991 (.jump 1019)
  let d ← machine.path c b 1019 1019 (.jump 1029)
  let done ← machine.path c d 1029 1031 .ret
  done.check [("_0",.denied)] (events ++ [.denied])

def advance (c : Code) : Option Unit := do
  let s : State V := {env := ("_97",.next)::("_80",.field)::loop}
  let window ← machine.path c s 618 620 (checked "_103" 621 964)
  window.check [("_103",.present)] [.step,.present]
  denied c window 964 [.step,.present]
  let row ← machine.path c window 621 625 sized
  let calls : List V := [.step,.present,.id,.check]
  row.check (("_114",.field)::active) calls
  let store ← machine.path c row 626 626 (.jump 628)
  let a ← machine.path c store 628 628 (branch "_115" 629 630)
  a.check [("_115",.yes)] calls
  let b ← machine.path c a 629 629 (.jump 630)
  b.check (("_80",.advanced)::active) calls
  let unchanged ← machine.path c row 627 628 (branch "_115" 629 630)
  unchanged.check (("_115",.no)::("_80",.field)::active) calls

def choose (c : Code) : Option Unit := do
  let selected ← machine.path c {env := active} 630 635 (checked "_134" 636 954)
  let events : List V := [.sizePtr,.secPtr,.windowPtr,.selection,.checkedEdit]
  selected.check [("_134",.checkedEdit)] events
  denied c (← machine.path c selected 954 957 (.jump 967)) 967 events
  let decision ← machine.path c selected 636 638 (edit "Skip" 639 640)
  decision.check (("_133",.edit)::active) events
  let skip ← machine.path c decision 639 639 (.jump 641)
  let skipped ← machine.path c skip 641 641 (branch "_155" 642 643)
  skipped.check [("_155",.yes)] events
  let quiet ← machine.path c skipped 642 642 (.jump 944)
  let next ← machine.path c quiet 944 946 (.jump 58)
  next.check loop events
  let other ← machine.path c decision 640 641 (branch "_155" 642 643)
  other.check [("_155",.no)] events
  let logged ← machine.path c other 643 644 (edit "Defer" 645 651)
  logged.check (("_133",.edit)::active) (events ++ [.drift])

def drifted : Env V := ("_133",.edit)::active
def placed : Env V := [("_171",.secOff),("_180",.winOff),("_198",.job)] ++ drifted

def offsets (c : Code) : Option Unit := do
  let positions ← machine.path c {env := drifted} 651 653 (checked "_164" 654 949)
  positions.check [("_164",.atFields)] [.positions,.atFields]
  let bad ← machine.path c positions 949 951 (.jump 957)
  denied c (← machine.path c bad 957 957 (.jump 967)) 967 [.positions,.atFields]
  let job ← machine.path c positions 654 659 (present "_198" 660 940)
  let calls : List V := [.positions,.atFields,.keepSec,.secOff,.keepWindow,.winOff,.job]
  job.check placed calls
  let quiet ← machine.path c job 940 946 (.jump 58)
  quiet.check loop (calls ++ [.refresh,.unplaced])

def copy (c : Code) : Option Unit := do
  let size ← machine.path c {env := placed} 660 660 (edit "Restore" 661 758)
  size.check [("_196",.base),("_197",.length)]
  let deleted ← machine.path c size 661 662 (present "_203" 663 714)
  deleted.check [("_203",.cuts),("_202",.change)] [.cuts]
  let eq ← machine.path c deleted 714 714 (branch "_263" 715 737)
  eq.check [("_263",.differs)] [.cuts]
  let slot ← machine.path c eq 737 738 (.jump 739)
  slot.check [("_290",.patched)] [.cuts,.patched]
  let pushed ← machine.path c slot 739 747 (.jump 943) store
  let next ← machine.path c pushed 943 946 (.jump 58)
  next.check loop [.cuts,.patched,.marked,.op,.secNote,.winNote,.pushed]

def ready (c : Code) : Option Unit := do
  advance c
  choose c
  offsets c
  copy c

set_option maxRecDepth 32768
set_option maxHeartbeats 60000000

theorem decoded : ready program = some () := by decide +kernel

end LinkPatch.Builder.Iteration
#print axioms LinkPatch.Builder.Iteration.decoded
