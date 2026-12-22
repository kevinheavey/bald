import Control_bald_output_patch_validate
import LinkValidationWindowValues

/-! Validate the non-growing Window arm, including offset=None, every
bounds rejection, empty destinations and arbitrary interval counts.
Rejoining the outer loop requires exactly one Window push on success. -/
namespace LinkPatch.Validation.Window
open Mutation Control_bald_output_patch_validate

def program : Code := ⟨fn_validate,data_fn_validate⟩
def mode := Aeneas.Control.Exit.switch (.variant "(*_119)")
  [("bald_input_cache_patch::PatchMode::Window",204),("bald_input_cache_patch::PatchMode::Gaps",317),
   ("bald_input_cache_patch::PatchMode::FieldWrites",485),("bald_input_cache_patch::PatchMode::Resize",514)] none

def context : Env V :=
  [("_1",.map),("_16",.destinations),("_93",.operations),("_110",.file),("_114",.outputs)]

def placed : Env V :=
  [("_118",.patch),("_120",.union),("_122",.output),("_133",.stop),("_148",.slot)] ++ context

def failed (c : Code) (s : State V) (effects : List V) : Option Unit := do
  let a ← machine.path c s 788 791 (.jump 850)
  let b ← machine.path c a 850 851 (.jump 868)
  let d ← machine.path c b 868 868 (.jump 883)
  let f ← machine.path c d 883 884 (.jump 911)
  let done ← machine.path c f 911 911 .ret
  done.check [("_0",.failure)] effects

def output (c : Code) : Option Unit := do
  let init : State V := {env := ("_115",.next)::context}
  let sectionAt ← machine.path c init 203 203 mode
  sectionAt.check [("_119",.mode)]
  let dest ← machine.path c sectionAt 204 207 (checked "_124" 208 304)
  dest.check [("_124",.checkedRange)] [.range]
  failed c (← machine.path c dest 304 308 (.jump 788)) [.range]
  let candidate ← machine.path c dest 208 208 (present "_123" 209 302)
  candidate.check ([("_123",.presentRange),("_118",.patch),("_120",.union),("_121",.tail)] ++ context)
    [.range]
  let absent ← machine.path c candidate 302 303 (.jump 801)
  let skip ← machine.path c absent 801 801 (.jump 200)
  skip.check context [.range]

def input (c : Code) : Option Unit := do
  let init : State V := {env :=
    [("_123",.presentRange),("_118",.patch),("_120",.union),("_121",.tail)] ++ context}
  let endAt ← machine.path c init 209 215 (checked "_134" 216 289)
  endAt.check [("_134",.gotInput)] [.checkedInput]
  let invalid ← machine.path c endAt 289 293 (.jump 308)
  failed c (← machine.path c invalid 308 308 (.jump 788)) [.checkedInput]
  let slot ← machine.path c endAt 216 220 (checked "_149" 221 276)
  slot.check [("_149",.checkedSlot)] [.checkedInput,.reserved]
  let outside ← machine.path c slot 276 280 (.jump 293)
  let err ← machine.path c outside 293 293 (.jump 308)
  failed c (← machine.path c err 308 308 (.jump 788)) [.checkedInput,.reserved]
  let growth ← machine.path c slot 221 222 (branch "_158" 223 241)
  growth.check (("_158",.extendsPast)::placed) [.checkedInput,.reserved]

def destination (c : Code) : Option Unit := do
  let test ← machine.path c {env := placed} 241 243 (branch "_170" 244 245)
  test.check [("_170",.empty)]
  let empty ← machine.path c test 244 244 (.jump 248)
  empty.check placed
  let nonempty ← machine.path c test 245 247 (.jump 248)
  nonempty.check placed [.pushed]

def loop : Env V := ("_176",.previous)::("_181",.windows)::placed

def start (c : Code) : Option Unit := do
  let init ← machine.path c {env := placed} 248 251 (.jump 252)
  init.check loop [.view,.iterator]
  let next ← machine.path c init 252 253 (casesOf "_182" 254 261)
  next.check (("_182",.step)::loop) [.view,.iterator,.step]

def step (c : Code) : Option Unit := do
  let state : State V := {env := ("_182",.step)::loop}
  let first ← machine.path c state 261 261 (branch "_186" 262 263)
  first.check [("_186",.overlap)]
  let a ← machine.path c first 262 262 (.jump 268)
  a.check []
  let second ← machine.path c first 263 263 (branch "_189" 264 265)
  second.check [("_189",.reversed)]
  let b ← machine.path c second 264 264 (.jump 268)
  b.check []
  let third ← machine.path c second 265 266 (branch "_192" 267 273)
  third.check [("_192",.exceeds)]
  let bad ← machine.path c third 267 267 (.jump 268)
  bad.check []
  let valid ← machine.path c third 273 273 (.jump 252)
  valid.check (("_176",.endAt)::("_181",.windows)::placed)

def reject (c : Code) : Option Unit := do
  let bad ← machine.path c {env := []} 268 272 (.jump 280)
  let next ← machine.path c bad 280 280 (.jump 293)
  let err ← machine.path c next 293 293 (.jump 308)
  failed c (← machine.path c err 308 308 (.jump 788)) []

def push (c : Code) : Option Unit := do
  let state : State V := {env := ("_182",.step)::loop}
  let issued ← machine.path c state 254 258 (.jump 581)
  let done ← machine.path c issued 581 581 (.jump 200)
  done.check context [.source,.view,.issued]

def ready (c : Code) : Option Unit := do
  output c
  input c
  destination c
  start c
  step c
  reject c
  push c

set_option maxRecDepth 32768
set_option maxHeartbeats 60000000

theorem decoded : ready program = some () := by decide +kernel

end LinkPatch.Validation.Window
#print axioms LinkPatch.Validation.Window.decoded
