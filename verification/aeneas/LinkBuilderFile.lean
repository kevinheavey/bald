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
  let out ← machine.path c s pc 1015 .ret
  out.check [("_0",.reject)] events

def aborted (c : Code) (s : State V) (pc : Nat) (events : List V) : Option Unit := do
  let exit ← machine.path c s pc 1003 (.jump 1013)
  endAt c exit 1013 events

def read (c : Code) : Option Unit := do
  let blob ← machine.path c {env := args} 0 1 (branch "_7" 2 3)
  blob.check [("_7",.empty)] [.empty]
  endAt c (← machine.path c blob 2 2 (.jump 1014)) 1014 [.empty]
  let decoded ← machine.path c blob 3 5 (checked "_10" 6 1010)
  let first : List V := [.empty,.decoded,.gotBlob]
  decoded.check [("_10",.gotBlob)] first
  endAt c decoded 1010 (first ++ [.reject])
  let take ← machine.path c decoded 6 11 (checked "_17" 12 1000)
  let calls := first ++ [.bytes,.computed,.gotFp]
  take.check [("_17",.gotFp)] calls
  aborted c take 1000 (calls ++ [.reject])
  let ready ← machine.path c take 12 13 (.jump 14)
  ready.check loaded calls

def mismatch (c : Code) (s : State V) (pc : Nat) (events : List V) : Option Unit := do
  let jump ← machine.path c s pc pc (.jump 25)
  let denied ← machine.path c jump 25 25 (.jump 975)
  aborted c (← machine.path c denied 975 975 (.jump 1003)) 1003 events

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
  let strings ← machine.path c header 23 23 (branch "_44" 24 26)
  strings.check [("_44",.changedStrings)] tests
  let denied ← machine.path c strings 24 25 (.jump 975)
  aborted c (← machine.path c denied 975 975 (.jump 1003)) 1003 tests
  let aggregate ← machine.path c strings 26 30 (branch "_51" 31 32)
  let calls := tests ++ [.vector,.vector,.slice,.hash]
  aggregate.check ([("_51",.changedGroup),("_47",.vector),("_48",.vector)] ++ loaded) calls
  let changed ← machine.path c aggregate 31 31 (.jump 972)
  aborted c (← machine.path c changed 972 975 (.jump 1003)) 1003 calls

def initial : Env V :=
  [("_59",.origin),("_62",.vector),("_63",.vector),("_64",.vector),("_65",.vector),
   ("_66",.no),("_67",.flags),("_69",.flags),("_71",.vector),("_72",.no),("_73",.no),
   ("_74",.sizeStart),("_76",.parallel),("_90",.iter),("_47",.vector),("_48",.vector)] ++ loaded

def launch (c : Code) : Option Unit := do
  let s : State V := {env := ("_47",.vector)::("_48",.vector)::loaded}
  let someWindows ← machine.path c s 32 43 (checked "_78" 44 961)
  let calls : List V := [.n,.vector,.vector,.vector,.vector,.flags,.flags,.vector,.sizeStart,.taken,.found]
  someWindows.check [("_78",.found)] calls
  let fail ← machine.path c someWindows 961 975 (.jump 1003)
  aborted c fail 1003 (calls ++ [.reject])
  let start ← machine.path c someWindows 44 51 (.jump 52)
  let init := calls ++ [.parallel,.slice,.items,.indexed,.iter]
  start.check initial init
  let more ← machine.path c start 52 53 (casesOf "_91" 54 602)
  more.check (("_91",.next)::initial) (init ++ [.next])

def last : Env V :=
  [("_47",.vector),("_48",.vector),("_62",.vector),("_63",.output),("_64",.drifted),
   ("_65",.vector),("_66",.no),("_71",.defer),("_72",.no),("_73",.no)] ++ loaded

def finish (c : Code) : Option Unit := do
  let tail ← machine.path c {env := last} 54 57 (casesOf "_555" 58 443)
  let calls : List V := [.exhausted,.endAt]
  tail.check [("_555",.endAt)] calls
  let syms ← machine.path c tail 58 60 (branch "_752" 61 223)
  syms.check [("_752",.no)] calls
  let frames ← machine.path c syms 223 223 (branch "_1027" 224 383)
  frames.check [("_1027",.no)] calls
  let file ← machine.path c frames 383 410 (.jump 1015)
  let result ← machine.path c file 1015 1015 .ret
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
