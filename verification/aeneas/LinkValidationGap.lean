import LinkValidationWindow
import LinkValidationGapValues

/-! Interpret the Gaps arm of validate for a slot that does not grow.
Check both skip and reserve paths, one arbitrary iteration, every
checked failure, and the operation that rejoins the section loop. -/
namespace LinkPatch.Validation.Gap
open Mutation

abbrev program := Window.program

def context : Env V :=
  [("_1",.map),("_16",.destinations),("_93",.operations),("_110",.file),("_114",.outputs)]

def placed : Env V :=
  [("_118",.patch),("_217",.copies),("_219",.output),("_230",.slot)] ++ context

def failed (c : Code) (s : State V) (effects : List V) : Option Unit := do
  let a ← machine.path c s 788 791 (.jump 850)
  let b ← machine.path c a 850 851 (.jump 868)
  let d ← machine.path c b 868 868 (.jump 883)
  let f ← machine.path c d 883 884 (.jump 911)
  let done ← machine.path c f 911 911 .ret
  done.check [("_0",.failure)] effects

def rejected (c : Code) (s : State V) (effects : List V) : Option Unit := do
  let a ← machine.path c s 445 446 (.jump 461)
  let b ← machine.path c a 461 461 (.jump 476)
  failed c (← machine.path c b 476 476 (.jump 788)) effects

def output (c : Code) : Option Unit := do
  let init : State V := {env := ("_115",.next)::context}
  let sectionAt ← machine.path c init 203 203 Window.mode
  sectionAt.check [("_119",.mode)]
  let dest ← machine.path c sectionAt 317 320 (checked "_221" 321 472)
  dest.check [("_221",.checkedRange)] [.range]
  failed c (← machine.path c dest 472 476 (.jump 788)) [.range]
  let candidate ← machine.path c dest 321 321 (present "_220" 322 470)
  candidate.check [("_220",.presentRange)] [.range]
  let absent ← machine.path c candidate 470 471 (.jump 801)
  let skip ← machine.path c absent 801 801 (.jump 200)
  skip.check context [.range]
  let slot ← machine.path c candidate 322 326 (checked "_231" 327 457)
  slot.check [("_231",.checkedSlot)] [.range,.reserved]
  let err ← machine.path c slot 457 461 (.jump 476)
  failed c (← machine.path c err 476 476 (.jump 788)) [.range,.reserved]
  let growth ← machine.path c slot 327 328 (branch "_240" 329 347)
  growth.check (("_240",.extendsPast)::placed) [.range,.reserved]

def destination (c : Code) : Option Unit := do
  let test ← machine.path c {env := placed} 347 349 (branch "_252" 350 351)
  test.check [("_252",.empty)]
  let empty ← machine.path c test 350 350 (.jump 354)
  empty.check placed
  let nonempty ← machine.path c test 351 353 (.jump 354)
  nonempty.check placed [.pushed]

def frame : Env V := ("_261",.allocated)::("_266",.iterator)::placed

def loop : Env V := ("_258",.prevSrc)::("_259",.prevDst)::frame

def start (c : Code) : Option Unit := do
  let init ← machine.path c {env := placed} 354 357 (.jump 358)
  init.check loop [.allocated,.iterator]
  let next ← machine.path c {env := loop} 358 359 (casesOf "_267" 360 369)
  next.check (("_267",.step)::loop) [.step]

def measured : Env V :=
  [("_270",.copy),("_271",.len),("_280",.stop)] ++ loop

def measure (c : Code) : Option Unit := do
  let state : State V := {env := ("_267",.step)::loop}
  let len ← machine.path c state 369 372 (checked "_272" 373 441)
  len.check [("_272",.checkedDiff)] [.sub]
  rejected c (← machine.path c len 441 444 (.jump 445)) [.sub]
  let dest ← machine.path c len 373 377 (checked "_281" 378 428)
  dest.check [("_281",.checkedDest)] [.sub,.destEnd]
  rejected c (← machine.path c dest 428 432 (.jump 445)) [.sub,.destEnd]
  let ok ← machine.path c dest 378 378 (.jump 379)
  ok.check measured [.sub,.destEnd]

def order (c : Code) : Option Unit := do
  let first ← machine.path c {env := measured} 379 379 (branch "_292" 380 381)
  first.check [("_292",.srcOverlap)]
  let a ← machine.path c first 380 380 (.jump 383)
  a.check []
  let second ← machine.path c first 381 381 (branch "_295" 382 388)
  second.check (("_295",.dstOverlap)::measured)
  let b ← machine.path c second 382 382 (.jump 383)
  b.check []
  let bad ← machine.path c {env := []} 383 387 (.jump 432)
  rejected c (← machine.path c bad 432 432 (.jump 445)) []

def advance (c : Code) : Option Unit := do
  let src ← machine.path c {env := measured} 388 391 (checked "_309" 392 415)
  src.check [("_309",.checkedStart)] [.add]
  let err ← machine.path c src 415 419 (.jump 432)
  rejected c (← machine.path c err 432 432 (.jump 445)) [.add]
  let last ← machine.path c src 392 397 (checked "_318" 398 403)
  last.check [("_318",.checkedEnd)] [.add,.srcEnd]
  let truncated ← machine.path c last 403 406 (.jump 419)
  let next ← machine.path c truncated 419 419 (.jump 432)
  rejected c (← machine.path c next 432 432 (.jump 445)) [.add,.srcEnd]
  let ok ← machine.path c last 398 402 (.jump 358)
  ok.check (("_258",.last)::("_259",.stop)::frame) [.add,.srcEnd,.source,.copied]

def push (c : Code) : Option Unit := do
  let state : State V := {env := ("_267",.step)::loop}
  let issued ← machine.path c state 360 364 (.jump 581)
  let done ← machine.path c issued 581 581 (.jump 200)
  done.check context [.issued]

def ready (c : Code) : Option Unit := do
  output c
  destination c
  start c
  measure c
  order c
  advance c
  push c

set_option maxRecDepth 32768
set_option maxHeartbeats 60000000

theorem decoded : ready program = some () := by decide +kernel

end LinkPatch.Validation.Gap
#print axioms LinkPatch.Validation.Gap.decoded
