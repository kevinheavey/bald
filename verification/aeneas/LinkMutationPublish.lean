import Control_bald_fast_relink
import LinkMutationPublishValues

/-! The patch verdict arm, the success continuation of and_then and
the map closure that hands the very same dirty ranges to note_patched.
The output is settled at its working name before that,
and the cache commit follows it. Either error goes through discard
and returns None, with or without statistics. -/
namespace LinkPatch.Mutation.Publish
open Aeneas.Control Control_bald_fast_relink

def mode : Code := ⟨fn_mode,data_fn_mode⟩
def publish : Code := ⟨fn_publish,data_fn_publish⟩
def preserve : Code := ⟨fn_preserve,data_fn_preserve⟩

def input : Env V :=
  [("_1",.par),("_2",.cache),("_3",.verdict),("_4",.path),("_5",.tx),("_6",.mode),
   ("_7",.diagnostics),("_8",.stats),("_9",.timer)]
def results : Env V := [("_10",.replay),("_61",.plan),("_67",.installed)] ++ input
def verdict := Exit.switch (.variant "_3")
  [("bald_fast_relink_plan::FastVerdict::Full",1),("bald_fast_relink_plan::FastVerdict::Null",33),
   ("bald_fast_relink_plan::FastVerdict::Patch",74)] none
def result := Exit.switch (.variant "_67")
  [("core::result::Result::Ok",85),("core::result::Result::Err",105)] none

def patch (c : Code) : Option Unit := do
  let state ← machine.path c {env := input} 0 0 verdict
  state.check [("_3",.verdict)]
  let attempt ← machine.path c state 74 79 (branch "_84" 80 83)
  attempt.check (("_84",.error)::results) [.patched,.installed]
  let discarded ← machine.path c attempt 80 82 (.jump 84)
  let next ← machine.path c discarded 84 84 result
  next.check results [.patched,.installed,.discarded]
  let done ← machine.path c attempt 83 84 result
  done.check results [.patched,.installed]

def forward (p f : Code) : Option Unit := do
  let sent ← machine.path p {env := [("_1",.install),("_2",.dirtyArgs)]} 0 5 .ret
  sent.check [("_0",.mapped)] [.settled,.publish,.mapped]
  let intact ← machine.path f {env := [("_1",.keep),("_2",.unitArgs)]} 0 1 .ret
  intact.check [("_0",.ranges)]

def rejected (c : Code) : Option Unit := do
  let error ← machine.path c {env := results} 105 105 (branch "_131" 106 114)
  error.check [("_131",.stats)]
  let silent ← machine.path c error 114 120 .ret
  silent.check [("_0",.none)]
  let report ← machine.path c error 106 111 (.jump 114)
  let verbose ← machine.path c report 114 120 .ret
  verbose.check [("_0",.none)] [.written]

def digests (c : Code) : Option Unit := do
  let done ← machine.path c {env := results} 85 87 (present "_90" 88 91)
  done.check [("_90",.digests),("_89",.ranges)] [.digests]
  let skip ← machine.path c done 91 91 (.jump 92)
  skip.check results [.digests]
  let record ← machine.path c done 88 90 (.jump 92)
  record.check results [.digests,.noted]

def accepted (c : Code) : Option Unit := do
  let cache ← machine.path c {env := results} 92 102 (.jump 116)
  let done ← machine.path c cache 116 120 .ret
  done.check [("_0",.used)] [.replayed,.committed,.hint,.phase]

def ready (c p f : Code) : Option Unit := do
  patch c
  forward p f
  rejected c
  digests c
  accepted c

set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

theorem called : patch mode = some () := by decide +kernel
theorem returned : forward publish preserve = some () := by decide +kernel
theorem declined : rejected mode = some () := by decide +kernel
theorem noted : digests mode = some () := by decide +kernel
theorem committed : accepted mode = some () := by decide +kernel

theorem decoded : ready mode publish preserve = some () := by
  rw [ready,called,returned,declined,noted,committed]
  rfl

end LinkPatch.Mutation.Publish
#print axioms LinkPatch.Mutation.Publish.decoded
