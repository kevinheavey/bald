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
  [("_3",.data),("_6",.old),("_9",.blob),("_16",.fp),("_59",.origin),
   ("_63",.output),("_64",.drifted),("_69",.flags),("_76",.parallel),("_90",.cursor)]
def active : Env V :=
  [("_94",.index),("_95",.sec),("_96",.windows),("_103",.id),("_105",.check)] ++ loop

def sized := Aeneas.Control.Exit.switch (.variant "_105")
  [("bald_input_fingerprint::SectionCheck::Hashed",610),
   ("bald_input_fingerprint::SectionCheck::Output",610)] (some 611)

def edit (name : String) (yes no : Nat) :=
  Aeneas.Control.Exit.switch (.variant "_127")
    [("bald_input_cache_patch::Edit::" ++ name,yes)] (some no)

def denied (c : Code) (s : State V) (pc : Nat) (events : List V) : Option Unit := do
  let a ← machine.path c s pc 952 (.jump 964)
  let b ← machine.path c a 964 975 (.jump 1003)
  let d ← machine.path c b 1003 1003 (.jump 1013)
  let done ← machine.path c d 1013 1015 .ret
  done.check [("_0",.denied)] (events ++ [.denied])

def advance (c : Code) : Option Unit := do
  let s : State V := {env := ("_91",.next)::("_74",.field)::loop}
  let window ← machine.path c s 602 604 (checked "_97" 605 948)
  window.check [("_97",.present)] [.step,.present]
  denied c window 948 [.step,.present]
  let row ← machine.path c window 605 609 sized
  let calls : List V := [.step,.present,.id,.check]
  row.check (("_108",.field)::active) calls
  let store ← machine.path c row 610 610 (.jump 612)
  let a ← machine.path c store 612 612 (branch "_109" 613 614)
  a.check [("_109",.yes)] calls
  let b ← machine.path c a 613 613 (.jump 614)
  b.check (("_74",.advanced)::active) calls
  let unchanged ← machine.path c row 611 612 (branch "_109" 613 614)
  unchanged.check (("_109",.no)::("_74",.field)::active) calls

def choose (c : Code) : Option Unit := do
  let selected ← machine.path c {env := active} 614 619 (checked "_128" 620 938)
  let events : List V := [.sizePtr,.secPtr,.windowPtr,.selection,.checkedEdit]
  selected.check [("_128",.checkedEdit)] events
  denied c (← machine.path c selected 938 941 (.jump 951)) 951 events
  let decision ← machine.path c selected 620 622 (edit "Skip" 623 624)
  decision.check (("_127",.edit)::active) events
  let skip ← machine.path c decision 623 623 (.jump 625)
  let skipped ← machine.path c skip 625 625 (branch "_149" 626 627)
  skipped.check [("_149",.yes)] events
  let quiet ← machine.path c skipped 626 626 (.jump 928)
  let next ← machine.path c quiet 928 930 (.jump 52)
  next.check loop events
  let other ← machine.path c decision 624 625 (branch "_149" 626 627)
  other.check [("_149",.no)] events
  let logged ← machine.path c other 627 628 (edit "Defer" 629 635)
  logged.check (("_127",.edit)::active) (events ++ [.drift])

def drifted : Env V := ("_127",.edit)::active
def placed : Env V := [("_165",.secOff),("_174",.winOff),("_192",.job)] ++ drifted

def offsets (c : Code) : Option Unit := do
  let positions ← machine.path c {env := drifted} 635 637 (checked "_158" 638 933)
  positions.check [("_158",.atFields)] [.positions,.atFields]
  let bad ← machine.path c positions 933 935 (.jump 941)
  denied c (← machine.path c bad 941 941 (.jump 951)) 951 [.positions,.atFields]
  let job ← machine.path c positions 638 643 (present "_192" 644 924)
  let calls : List V := [.positions,.atFields,.keepSec,.secOff,.keepWindow,.winOff,.job]
  job.check placed calls
  let quiet ← machine.path c job 924 930 (.jump 52)
  quiet.check loop (calls ++ [.refresh,.unplaced])

def copy (c : Code) : Option Unit := do
  let size ← machine.path c {env := placed} 644 644 (edit "Restore" 645 742)
  size.check [("_190",.base),("_191",.length)]
  let deleted ← machine.path c size 645 646 (present "_197" 647 698)
  deleted.check [("_197",.cuts),("_196",.change)] [.cuts]
  let eq ← machine.path c deleted 698 698 (branch "_257" 699 721)
  eq.check [("_257",.differs)] [.cuts]
  let slot ← machine.path c eq 721 722 (.jump 723)
  slot.check [("_284",.patched)] [.cuts,.patched]
  let pushed ← machine.path c slot 723 731 (.jump 927) store
  let next ← machine.path c pushed 927 930 (.jump 52)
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
