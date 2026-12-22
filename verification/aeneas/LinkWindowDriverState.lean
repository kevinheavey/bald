import LinkWindowDriverArgs

/-! Evaluate all writes on a path, including the arguments of mutable
calls whose results are discarded. Record each stateful call exactly
once. An unrecognized operation, edge or write fails the projection. -/
namespace LinkPatch.Driver
open Aeneas.Control Control_bald_output_patch_windows

def construct (name : String) (fields : List Value) : Option Value := do
  if List.isPrefixOf "()<&".toList name.toList then
    guard (fields = [.part,.patch])
    return .pair
  guard fields.isEmpty
  let s := "bald_output_patch_windows::parallel_windows::{closure"
  if List.isPrefixOf (s ++ "}<").toList name.toList then return .holeFn
  if List.isPrefixOf (s ++ "#1}<").toList name.toList then return .keyFn
  if List.isPrefixOf (s ++ "#2}<").toList name.toList then return .overlapFn
  if List.isPrefixOf (s ++ "#3}<").toList name.toList then return .workerFn
  none

def rhs (e : Env) : Data.Rhs → Option Value
  | .use a => arg e a
  | .other s => borrow e s
  | .binary .lt a (.read "bald_output_patch_windows::MIN_PATCHES" .usize) =>
    deriveFrom (arg e a) .count .small
  | .binary .lt a (.int .usize (.ofNat n)) => deriveFrom (arg e a) .workers (.tooFew n)
  | .binary op a b => do
    match op, ← arg e a, ← arg e b with
    | .ne,.slotEnd,.stop => some .slack
    | .gt,.stop,.capacity => some .past
    | .gt,.earlierEnd,.laterStart => some .conflict
    | .sub .panic,.right,.left => some .width
    | _,_,_ => none
  | .construct ty none fields => do construct ty (← fields.mapM (arg e))
  | .call name xs => do call name (← xs.mapM (arg e))
  | _ => none

structure State where
  env : Env
  events : List Value := []

private def record (v : Value) (events : List Value) :=
  match v with
  | .next | .item | .total | .enqueue | .sort | .overlap | .cut | .save | .launched | .write =>
    v :: events
  | _ => events

def step (s : State) (w : Data.Write) : Option State := do
  let v ← rhs s.env w.value
  guard (w.place.toList.take 1 == ['_'] && (w.place.toList.drop 1).all Char.isDigit)
  let events := match w.value with
    | .call .. => record v s.events
    | _ => s.events
  return ⟨(w.place,v) :: s.env,events⟩

structure Code where
  ctrl : Program
  data : Data.Table

private def aligns : List Op → List Data.Write → Bool
  | [],[] => true
  | .drop _::xs,ys => aligns xs ys
  | .assign p _::xs,w::ys | .call p _::xs,w::ys => p == w.place && aligns xs ys
  | _,_ => false

def Code.path (m : Code) (init : State) (lo hi : Nat) (exit : Exit) : Option State := do
  let mut s := init
  for pc in [lo:hi+1] do
    let some b ← m.ctrl[pc]? | none
    let row ← m.data.row? pc
    guard (b.exit = if pc = hi then exit else .jump (pc+1))
    guard (aligns b.ops row)
    s ← row.foldlM step s
  return s

def State.expect (s : State) (bindings : Env) (events : List Value := []) : Option Unit := do
  guard (s.events = events.reverse)
  guard (bindings.all fun (p,v) => s.env.lookup p == some v)

def branch (place : String) (yes no : Nat) :=
  Exit.switch (.value ("move " ++ place)) [("true",yes),("false",no)] none

def casesOf (place : String) (empty more : Nat) :=
  Exit.switch (.variant place)
    [("core::option::Option::None",empty),("core::option::Option::Some",more)] none

def closure (m : Code) (last : Nat) (arg result : Value) (events : List Value := []) :
    Option Unit := do
  let s ← m.path {env := [("_2",arg)]} 0 last .ret
  s.expect [("_0",result)] events

def closures : Option Unit := do
  closure ⟨fn_size,data_fn_size⟩ 0 .holeArg .width
  closure ⟨fn_key,data_fn_key⟩ 2 .keyArg .key
  closure ⟨fn_overlap,data_fn_overlap⟩ 4 .pairArg .conflict
  closure ⟨fn_launch,data_fn_launch⟩ 1 .jobArg .write [.write]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
theorem helpers : closures = some () := by decide +kernel

end LinkPatch.Driver
