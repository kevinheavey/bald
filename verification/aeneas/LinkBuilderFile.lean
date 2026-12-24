import LinkBuilderFileValues
import Control_bald_input_cache_patch

/-! Normal edges of build_patch_file through the shape checks, both
iterators, the exits for an empty deferred queue and the final PatchFile. -/
namespace LinkPatch.Builder.File
open Mutation Control_bald_input_cache_patch

def program : Code := ⟨fn_build,data_fn_build⟩
def args : Env V :=
  [("_1",.cached),("_2",.candidate),("_3",.data),("_4",.newHash),("_5",.time),("_6",.old)]
def loaded : Env V := [("_9",.blob),("_16",.fp)] ++ args

def endAt (c : Code) (s : State V) (pc : Nat) (events : List V) : Option Unit := do
  let out ← machine.path c s pc 1042 .ret
  out.check [("_0",.reject)] events

def aborted (c : Code) (s : State V) (pc : Nat) (events : List V) : Option Unit := do
  let exit ← machine.path c s pc 1030 (.jump 1040)
  endAt c exit 1040 events

def read (c : Code) : Option Unit := do
  let blob ← machine.path c {env := args} 0 1 (branch "_7" 2 3)
  blob.check [("_7",.empty)] [.empty]
  endAt c (← machine.path c blob 2 2 (.jump 1041)) 1041 [.empty]
  let decoded ← machine.path c blob 3 5 (checked "_10" 6 1037)
  let first : List V := [.empty,.decoded,.gotBlob]
  decoded.check [("_10",.gotBlob)] first
  endAt c decoded 1037 (first ++ [.reject])
  let take ← machine.path c decoded 6 11 (checked "_17" 12 1027)
  let calls := first ++ [.bytes,.computed,.gotFp]
  take.check [("_17",.gotFp)] calls
  aborted c take 1027 (calls ++ [.reject])
  let ready ← machine.path c take 12 13 (.jump 14)
  ready.check loaded calls

def mismatch (c : Code) (s : State V) (pc : Nat) (events : List V) : Option Unit := do
  let jump ← machine.path c s pc pc (.jump 30)
  let denied ← machine.path c jump 30 30 (.jump 1002)
  aborted c (← machine.path c denied 1002 1002 (.jump 1030)) 1030 events

def grouped (c : Code) (s : State V) (events : List V) : Option Unit := do
  let aggregate ← machine.path c s 32 36 (branch "_57" 37 38)
  let calls := events ++ [.vector,.vector,.slice,.hash]
  aggregate.check ([("_57",.changedGroup),("_53",.vector),("_54",.vector)] ++ loaded) calls
  let changed ← machine.path c aggregate 37 37 (.jump 999)
  aborted c (← machine.path c changed 999 1002 (.jump 1030)) 1030 calls

def shape (c : Code) : Option Unit := do
  let arch ← machine.path c {env := loaded} 14 15 (branch "_33" 16 17)
  arch.check [("_33",.different)] [.different]
  mismatch c arch 16 [.different]
  let count ← machine.path c arch 17 19 (branch "_36" 20 21)
  let tests : List V := [.different,.n,.count]
  count.check [("_36",.changedCount)] tests
  mismatch c count 20 tests
  let header ← machine.path c count 21 21 (branch "_41" 22 23)
  header.check [("_41",.changedHeader)] tests
  mismatch c header 22 tests
  let strings ← machine.path c header 23 23 (branch "_44" 24 25)
  strings.check [("_44",.changedStrings)] tests
  mismatch c strings 24 tests
  let layout ← machine.path c strings 25 25 (branch "_47" 26 32)
  layout.check [("_47",.incremental)] tests
  grouped c layout tests
  let falls ← machine.path c layout 26 28 (branch "_48" 29 31)
  let scanned := tests ++ [.bytes,.runsOn]
  falls.check [("_48",.runsOn)] scanned
  mismatch c falls 29 scanned
  grouped c (← machine.path c falls 31 31 (.jump 32)) scanned

def initial : Env V :=
  [("_65",.origin),("_68",.vector),("_69",.vector),("_70",.vector),("_71",.vector),
   ("_72",.no),("_73",.flags),("_75",.flags),("_77",.vector),("_78",.no),("_79",.no),
   ("_80",.sizeStart),("_82",.parallel),("_96",.iter),("_53",.vector),("_54",.vector)] ++ loaded

def launch (c : Code) : Option Unit := do
  let s : State V := {env := ("_53",.vector)::("_54",.vector)::loaded}
  let someWindows ← machine.path c s 38 49 (checked "_84" 50 988)
  let calls : List V := [.n,.vector,.vector,.vector,.vector,.flags,.flags,.vector,.sizeStart,.taken,.found]
  someWindows.check [("_84",.found)] calls
  let fail ← machine.path c someWindows 988 1002 (.jump 1030)
  aborted c fail 1030 (calls ++ [.reject])
  let start ← machine.path c someWindows 50 57 (.jump 58)
  let init := calls ++ [.parallel,.slice,.items,.indexed,.iter]
  start.check initial init
  let more ← machine.path c start 58 59 (casesOf "_97" 60 629)
  more.check (("_97",.next)::initial) (init ++ [.next])

def last : Env V :=
  [("_53",.vector),("_54",.vector),("_68",.vector),("_69",.output),("_70",.drifted),
   ("_71",.vector),("_72",.no),("_77",.defer),("_78",.no),("_79",.no)] ++ loaded

def finish (c : Code) : Option Unit := do
  let tail ← machine.path c {env := last} 60 63 (casesOf "_565" 64 470)
  let calls : List V := [.exhausted,.endAt]
  tail.check [("_565",.endAt)] calls
  let syms ← machine.path c tail 64 66 (branch "_762" 67 239)
  syms.check [("_762",.no)] calls
  let frames ← machine.path c syms 239 239 (branch "_1049" 240 410)
  frames.check [("_1049",.no)] calls
  let file ← machine.path c frames 410 437 (.jump 1042)
  let result ← machine.path c file 1042 1042 .ret
  result.check [("_0",.done)] (calls ++ [.vector,.name,.bytes,.len])

def ready (c : Code) : Option Unit := do
  read c
  shape c
  launch c
  finish c

set_option maxRecDepth 32768
set_option maxHeartbeats 60000000

theorem decoded : ready program = some () := by decide +kernel

end LinkPatch.Builder.File
#print axioms LinkPatch.Builder.File.decoded
