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
  [("bald_input_fingerprint::SectionCheck::Hashed",616),
   ("bald_input_fingerprint::SectionCheck::Output",616)] (some 617)

def edit (name : String) (yes no : Nat) :=
  Aeneas.Control.Exit.switch (.variant "_133")
    [("bald_input_cache_patch::Edit::" ++ name,yes)] (some no)

def denied (c : Code) (s : State V) (pc : Nat) (events : List V) : Option Unit := do
  let a ← machine.path c s pc 958 (.jump 970)
  let b ← machine.path c a 970 981 (.jump 1009)
  let d ← machine.path c b 1009 1009 (.jump 1019)
  let done ← machine.path c d 1019 1021 .ret
  done.check [("_0",.denied)] (events ++ [.denied])

def advance (c : Code) : Option Unit := do
  let s : State V := {env := ("_97",.next)::("_80",.field)::loop}
  let window ← machine.path c s 608 610 (checked "_103" 611 954)
  window.check [("_103",.present)] [.step,.present]
  denied c window 954 [.step,.present]
  let row ← machine.path c window 611 615 sized
  let calls : List V := [.step,.present,.id,.check]
  row.check (("_114",.field)::active) calls
  let store ← machine.path c row 616 616 (.jump 618)
  let a ← machine.path c store 618 618 (branch "_115" 619 620)
  a.check [("_115",.yes)] calls
  let b ← machine.path c a 619 619 (.jump 620)
  b.check (("_80",.advanced)::active) calls
  let unchanged ← machine.path c row 617 618 (branch "_115" 619 620)
  unchanged.check (("_115",.no)::("_80",.field)::active) calls

def choose (c : Code) : Option Unit := do
  let selected ← machine.path c {env := active} 620 625 (checked "_134" 626 944)
  let events : List V := [.sizePtr,.secPtr,.windowPtr,.selection,.checkedEdit]
  selected.check [("_134",.checkedEdit)] events
  denied c (← machine.path c selected 944 947 (.jump 957)) 957 events
  let decision ← machine.path c selected 626 628 (edit "Skip" 629 630)
  decision.check (("_133",.edit)::active) events
  let skip ← machine.path c decision 629 629 (.jump 631)
  let skipped ← machine.path c skip 631 631 (branch "_155" 632 633)
  skipped.check [("_155",.yes)] events
  let quiet ← machine.path c skipped 632 632 (.jump 934)
  let next ← machine.path c quiet 934 936 (.jump 58)
  next.check loop events
  let other ← machine.path c decision 630 631 (branch "_155" 632 633)
  other.check [("_155",.no)] events
  let logged ← machine.path c other 633 634 (edit "Defer" 635 641)
  logged.check (("_133",.edit)::active) (events ++ [.drift])

def drifted : Env V := ("_133",.edit)::active
def placed : Env V := [("_171",.secOff),("_180",.winOff),("_198",.job)] ++ drifted

def offsets (c : Code) : Option Unit := do
  let positions ← machine.path c {env := drifted} 641 643 (checked "_164" 644 939)
  positions.check [("_164",.atFields)] [.positions,.atFields]
  let bad ← machine.path c positions 939 941 (.jump 947)
  denied c (← machine.path c bad 947 947 (.jump 957)) 957 [.positions,.atFields]
  let job ← machine.path c positions 644 649 (present "_198" 650 930)
  let calls : List V := [.positions,.atFields,.keepSec,.secOff,.keepWindow,.winOff,.job]
  job.check placed calls
  let quiet ← machine.path c job 930 936 (.jump 58)
  quiet.check loop (calls ++ [.refresh,.unplaced])

def copy (c : Code) : Option Unit := do
  let size ← machine.path c {env := placed} 650 650 (edit "Restore" 651 748)
  size.check [("_196",.base),("_197",.length)]
  let deleted ← machine.path c size 651 652 (present "_203" 653 704)
  deleted.check [("_203",.cuts),("_202",.change)] [.cuts]
  let eq ← machine.path c deleted 704 704 (branch "_263" 705 727)
  eq.check [("_263",.differs)] [.cuts]
  let slot ← machine.path c eq 727 728 (.jump 729)
  slot.check [("_290",.patched)] [.cuts,.patched]
  let pushed ← machine.path c slot 729 737 (.jump 933) store
  let next ← machine.path c pushed 933 936 (.jump 58)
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
