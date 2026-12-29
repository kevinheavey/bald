import DriverBoundGateTrace

/-! Projected normal successors, compared with the two fresh rustc
dumps by DriverBoundGateCheck. bb14 is unreachable. Only the tag of
the diagnostic return and the two absent options constrain branching.
Keep both successors even at the GNU warning decision. -/
namespace LinkReference.Equivalence.DriverBoundGate
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def sites (failed : Bool) : List Nat :=
  if failed then
    List.range' 267 42 ++ [397,401,402] ++ List.range' 404 15 ++
      [450,451,456,457,458,459,462,463,464,465,468,469,470,471,472,628]
  else [267,268,309,354] ++ List.range' 382 12 ++ [418,449]

def events : Nat → List Op
  | 267 => [.diagnose]
  | 269 => [.take]
  | 308 => [.wrap]
  | 382 => [.numeric]
  | 383 => [.warn]
  | 384 => [.pack]
  | _ => []

def successors (failed : Bool) : Nat → List Nat
  | 268 => [if failed then 269 else 309]
  | 276 => [277,304]
  | 286 => [288,287]
  | 287 => [289,285]
  | 288 => [294]
  | 290 => [291,285]
  | 293 => [285]
  | 297 => [299,298]
  | 298 => [300]
  | 299 => [303]
  | 302 => [296]
  | 306 => [308,307]
  | 307 => [628]
  | 308 => [451]
  | 309 => [354]
  | 354 => [382]
  | 384 => [385,449]
  | 393 => [418]
  | 397 => [401]
  | 402 => [404]
  | 406 => [456,407]
  | 408 => [458,464,470]
  | 409 => [410,472]
  | 418 => []
  | 449 => [385]
  | 450 => [397]
  | 451 => [397,450]
  | 456 => [407,457]
  | 457 => [407]
  | 458 => [409,459]
  | 459 => [409]
  | 462 => [409,463]
  | 463 => [409]
  | 464 => [462,465]
  | 465 => [462]
  | 468 => [409,469]
  | 469 => [409]
  | 470 => [468,471]
  | 471 => [468]
  | 472 => [410]
  | 628 => [308]
  | pc => [pc+1]

def graph (failed : Bool) : Graph :=
  (sites failed).flatMap fun pc =>
    if pc == 418 then [⟨pc,[],none⟩]
    else (successors failed pc).map fun n => ⟨pc,events pc,some n⟩

def labels (failed : Bool) (pc : Nat) : List Op :=
  if failed then
    if pc == 267 then [.diagnose,.take,.wrap]
    else if pc ≤ 269 then [.take,.wrap]
    else if pc ≤ 308 || pc == 628 then [.wrap]
    else []
  else
    if pc == 267 then [.diagnose,.numeric,.warn,.pack]
    else if pc ≤ 382 then [.numeric,.warn,.pack]
    else if pc == 383 then [.warn,.pack]
    else if pc == 384 then [.pack]
    else []

theorem certified (failed : Bool) : valid (graph failed) (labels failed) = true := by
  cases failed <;> decide +kernel

def path (failed : Bool) :=
  if failed then
    [268,269,270,271,272,273,274,275,276,277,278,279,280,281,282,283,284,285,286,
     288,294,295,296,297,299,303,304,305,306,308,451,397,401,402,404,405,406,407,
     408,458,409,410,411,412,413,414,415,416,417,418]
  else [268,309,354,382,383,384,385,386,387,388,389,390,391,392,393,418]

theorem reachable (failed : Bool) : Returns (graph failed) 267 (labels failed 267) := by
  have h : admits (graph failed) 267 (path failed) = true := by
    cases failed <;> decide +kernel
  obtain ⟨w,run⟩ := possible h
  rwa [← exactWord (certified failed) run]

#print axioms certified
#print axioms reachable
end LinkReference.Equivalence.DriverBoundGate
