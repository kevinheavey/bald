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
  [("bald_input_fingerprint::SectionCheck::Hashed",637),
   ("bald_input_fingerprint::SectionCheck::Output",637)] (some 638)

def edit (name : String) (yes no : Nat) :=
  Aeneas.Control.Exit.switch (.variant "_133")
    [("bald_input_cache_patch::Edit::" ++ name,yes)] (some no)

def denied (c : Code) (s : State V) (pc : Nat) (events : List V) : Option Unit := do
  let a ← machine.path c s pc 979 (.jump 991)
  let b ← machine.path c a 991 1002 (.jump 1030)
  let d ← machine.path c b 1030 1030 (.jump 1040)
  let done ← machine.path c d 1040 1042 .ret
  done.check [("_0",.denied)] (events ++ [.denied])

def advance (c : Code) : Option Unit := do
  let s : State V := {env := ("_97",.next)::("_80",.field)::loop}
  let window ← machine.path c s 629 631 (checked "_103" 632 975)
  window.check [("_103",.present)] [.step,.present]
  denied c window 975 [.step,.present]
  let row ← machine.path c window 632 636 sized
  let calls : List V := [.step,.present,.id,.check]
  row.check (("_114",.field)::active) calls
  let store ← machine.path c row 637 637 (.jump 639)
  let a ← machine.path c store 639 639 (branch "_115" 640 641)
  a.check [("_115",.yes)] calls
  let b ← machine.path c a 640 640 (.jump 641)
  b.check (("_80",.advanced)::active) calls
  let unchanged ← machine.path c row 638 639 (branch "_115" 640 641)
  unchanged.check (("_115",.no)::("_80",.field)::active) calls

def choose (c : Code) : Option Unit := do
  let selected ← machine.path c {env := active} 641 646 (checked "_134" 647 965)
  let events : List V := [.sizePtr,.secPtr,.windowPtr,.selection,.checkedEdit]
  selected.check [("_134",.checkedEdit)] events
  denied c (← machine.path c selected 965 968 (.jump 978)) 978 events
  let decision ← machine.path c selected 647 649 (edit "Skip" 650 651)
  decision.check (("_133",.edit)::active) events
  let skip ← machine.path c decision 650 650 (.jump 652)
  let skipped ← machine.path c skip 652 652 (branch "_155" 653 654)
  skipped.check [("_155",.yes)] events
  let quiet ← machine.path c skipped 653 653 (.jump 955)
  let next ← machine.path c quiet 955 957 (.jump 58)
  next.check loop events
  let other ← machine.path c decision 651 652 (branch "_155" 653 654)
  other.check [("_155",.no)] events
  let logged ← machine.path c other 654 655 (edit "Defer" 656 662)
  logged.check (("_133",.edit)::active) (events ++ [.drift])

def drifted : Env V := ("_133",.edit)::active
def placed : Env V := [("_171",.secOff),("_180",.winOff),("_198",.job)] ++ drifted

def offsets (c : Code) : Option Unit := do
  let positions ← machine.path c {env := drifted} 662 664 (checked "_164" 665 960)
  positions.check [("_164",.atFields)] [.positions,.atFields]
  let bad ← machine.path c positions 960 962 (.jump 968)
  denied c (← machine.path c bad 968 968 (.jump 978)) 978 [.positions,.atFields]
  let job ← machine.path c positions 665 670 (present "_198" 671 951)
  let calls : List V := [.positions,.atFields,.keepSec,.secOff,.keepWindow,.winOff,.job]
  job.check placed calls
  let quiet ← machine.path c job 951 957 (.jump 58)
  quiet.check loop (calls ++ [.refresh,.unplaced])

def copy (c : Code) : Option Unit := do
  let size ← machine.path c {env := placed} 671 671 (edit "Restore" 672 769)
  size.check [("_196",.base),("_197",.length)]
  let deleted ← machine.path c size 672 673 (present "_203" 674 725)
  deleted.check [("_203",.cuts),("_202",.change)] [.cuts]
  let eq ← machine.path c deleted 725 725 (branch "_263" 726 748)
  eq.check [("_263",.differs)] [.cuts]
  let slot ← machine.path c eq 748 749 (.jump 750)
  slot.check [("_290",.patched)] [.cuts,.patched]
  let pushed ← machine.path c slot 750 758 (.jump 954) store
  let next ← machine.path c pushed 954 957 (.jump 58)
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
