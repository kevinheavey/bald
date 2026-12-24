import Control_bald_output_patch
import LinkMutationOpenValues

/-! All normal exits of patch_output_beside and PatchImage::open. An
error in opening, mapping, reading headers or validating comes back
without entering the mutation loop. -/
namespace LinkPatch.Mutation.Open
open Aeneas.Control Control_bald_output_patch

def entry : Code := ⟨fn_patch,data_fn_patch⟩
def image : Code := ⟨fn_open,data_fn_open⟩

def wrapper (c : Code) : Option Unit := do
  let start : State V := {env :=
    [("_1",.par),("_2",.path),("_3",.plan),("_4",.tx),("_5",.mode),("_6",.cache),("_7",.proved)]}
  let opened ← machine.path c start 0 2 (checked "_9" 3 9)
  opened.check [("_9",.opened)] [.open]
  let err ← machine.path c opened 9 13 .ret
  err.check [("_0",.failure)] [.open]
  let ok ← machine.path c opened 3 6 (.jump 13)
  let done ← machine.path c ok 13 13 .ret
  done.check [("_0",.patched)] [.open,.patched]

def input : Env V := [("_1",.path),("_2",.plan)]
def file : Env V := ("_3",.file) :: input
def mapped : Env V := ("_19",.map) :: file
def layout : Env V := [("_26",.arch),("_27",.exec)] ++ mapped

def failure (c : Code) (state : State V) (events : List V) : Option Unit := do
  let final ← machine.path c state 98 99 .ret
  final.check [("_0",.failure)] events

def descriptor (c : Code) : Option Unit := do
  let result ← machine.path c {env := input} 0 6 (checked "_4" 7 94)
  result.check (("_4",.fileTry)::input) [.descriptor]
  let err ← machine.path c result 94 99 .ret
  err.check [("_0",.failure)] [.descriptor]
  let opened ← machine.path c result 7 11 (checked "_20" 12 79)
  opened.check (("_20",.mapTry)::file) [.descriptor,.mapping]
  let bad ← machine.path c opened 79 83 (.jump 98)
  failure c bad [.descriptor,.mapping]

def headers (c : Code) : Option Unit := do
  let state : State V := {env := ("_20",.mapTry)::file}
  let map ← machine.path c state 12 17 (checked "_29" 18 64)
  map.check (("_29",.layoutTry)::mapped) [.ranges]
  let bad ← machine.path c map 64 68 (.jump 83)
  let err ← machine.path c bad 83 83 (.jump 98)
  failure c err [.ranges]
  let validated ← machine.path c map 18 24 (checked "_39" 25 47)
  validated.check (("_39",.validatedTry)::layout) [.ranges,.checked]
  let invalid ← machine.path c validated 47 51 (.jump 68)
  let next ← machine.path c invalid 68 68 (.jump 83)
  let fail ← machine.path c next 83 83 (.jump 98)
  failure c fail [.ranges,.checked]

def bundle (c : Code) : Option Unit := do
  let state : State V := {env := ("_39",.validatedTry)::layout}
  let image ← machine.path c state 25 36 (.jump 99)
  let done ← machine.path c image 99 99 .ret
  done.check [("_0",.success)]

def ready (e c : Code) : Option Unit := do
  wrapper e
  descriptor c
  headers c
  bundle c

set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

theorem entered : wrapper entry = some () := by decide +kernel
theorem opened : descriptor image = some () := by decide +kernel
theorem validated : headers image = some () := by decide +kernel
theorem bound : bundle image = some () := by decide +kernel

theorem decoded : ready entry image = some () := by
  rw [ready,entered,opened,validated,bound]
  rfl

end LinkPatch.Mutation.Open
#print axioms LinkPatch.Mutation.Open.decoded
