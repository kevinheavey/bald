import LinkCutOperands

/-! Cover every normal edge, with symbolic values on both back edges.
The iterator advances once per window. A deletion index lookup can
advance the two running counts together or end the inner loop. -/
namespace LinkPatch.Relax.Extracted
open Aeneas.Control Control_bald_input_patch_spans

private def step (s : Env × List Value) (w : Data.Write) : Option (Env × List Value) := do
  let v ← evaluate s.1 w.value
  let effects := match w.value,v with
    | .call ..,.vec | .call ..,.item | .call ..,.found => v::s.2
    | .call ..,.pushed _ => .append::s.2
    | _,_ => s.2
  return ((w.place,v)::s.1,effects)

private def fields : Op → Option String
  | .assign dst _ | .call dst _ => some dst
  | _ => none

private def path (p : Program) (t : Data.Table) (e : Env) (lo hi : Nat)
    (exit : Exit) (effects : List Value) : Option Env := do
  let mut state := (e,[])
  for pc in [lo:hi+1] do
    let some block ← p[pc]? | none
    let row ← t.row? pc
    let ops := block.ops.filter fun op => match op with
      | .drop _ => false
      | _ => true
    guard (ops.mapM fields = some (row.map (·.place)))
    guard (block.exit = if pc == hi then exit else .jump (pc+1))
    state ← row.foldlM step state
  guard (state.2 = effects)
  return state.1

private def branch (k : String) (yes no : Nat) :=
  Exit.switch (.value ("move " ++ k)) [("true",yes),("false",no)] none

private def checked (k : String) (yes no : Nat) :=
  Exit.switch (.variant k) [("core::ops::control_flow::ControlFlow::Continue",yes),
    ("core::ops::control_flow::ControlFlow::Break",no)] none

private def carries (e expected : Env) := expected.all fun (k,v) => e.lookup k == some v

private def fixed : Env := [("_2",.cuts),("_3",.len),("_4",.vec),("_22",.chain)]
private def cursors : Env := [("_9",.pos),("_10",.gone),("_11",.next)]
private def window : Env := ("_26",Value.window)::(cursors ++ fixed)

private def reject (p : Program) (t : Data.Table) (e : Env) (from_ : Nat) : Option Unit := do
  let final ← path p t e from_ 55 .ret []
  guard (final.lookup "_0" = some .failed)

private def visit (p : Program) (t : Data.Table) : Option Build := do
  let go := path p t
  let start ← go [("_1",.windows),("_2",.cuts),("_3",.len)] 0 5 (.jump 6) [.vec]
  guard (carries start ([("_9",.zero),("_10",.zero),("_11",.zero)] ++ fixed))
  let first ← go (cursors ++ fixed) 6 7 (.switch (.variant "_23")
    [("core::option::Option::None",8),("core::option::Option::Some",13)] none) [.item]
  guard (first.lookup "_23" = some .item)
  let result ← go first 8 12 (.jump 55) []
  let done ← go result 55 55 .ret []
  guard (done.lookup "_0" = some .kept)
  let a ← go first 13 13 (branch "_27" 14 15) []
  guard (a.lookup "_27" = some .unordered)
  let b ← go a 15 15 (branch "_30" 16 17) []
  guard (b.lookup "_30" = some .inverted)
  let c ← go b 17 17 (branch "_33" 18 20) []
  guard (c.lookup "_33" = some .past)
  for (i,e) in [(14,a),(16,b),(18,c)] do
    let fail ← go e i i (.jump 19) []
    let fail ← go fail 19 19 (.jump 51) []
    reject p t fail 51
  let d ← go c 20 20 (branch "_36" 21 28) []
  guard (d.lookup "_36" = some .gap)
  let pending ← go d 21 23 (checked "_45" 24 26) []
  guard (pending.lookup "_45" = some .sub)
  let err ← go pending 26 27 (.jump 51) []
  reject p t err 51
  let push ← go pending 24 25 (.jump 29) [.append]
  let some (.pushed fields) := push.lookup "_39" | none
  let skip ← go d 28 28 (.jump 29) []
  for e in [push,skip] do
    let inner ← go e 29 29 (.jump 30) []
    guard (carries inner (("_52",Value.start)::window))

  return fields

private def deletions (p : Program) (t : Data.Table) : Option Unit := do
  let go := path p t
  let read ← go (("_52",Value.prev)::window) 30 31
    (.switch (.variant "_53") [("core::option::Option::Some",32)] (some 56)) [.found]
  guard (read.lookup "_53" = some .found)
  let a ← go read 32 32 (branch "_60" 33 36) []
  guard (a.lookup "_60" = some .later)
  let b ← go a 33 33 (branch "_63" 34 35) []
  guard (b.lookup "_63" = some .room)
  let noneLeft ← go read 56 56 (.jump 57) []
  let beyond ← go b 34 34 (.jump 57) []
  for e in [noneLeft,beyond] do
    let done ← go e 57 57 (.jump 6) []
    guard (carries done ([("_9",.stop),("_10",.gone),("_11",.next)] ++ fixed))
  for (i,e) in [(35,b),(36,a)] do
    let inside ← go e i i (.jump 37) []
    let pending ← go inside 37 39 (checked "_67" 40 48) []
    guard (pending.lookup "_67" = some .plus)
    reject p t pending 48
    let x ← go pending 40 40 (branch "_75" 41 42) []
    guard (x.lookup "_75" = some .overlap)
    let y ← go x 42 42 (branch "_78" 43 44) []
    guard (y.lookup "_78" = some .outside)
    let z ← go y 44 44 (branch "_81" 45 47) []
    guard (z.lookup "_81" = some .empty)
    for (j,bad) in [(41,x),(43,y),(45,z)] do
      let failed ← go bad j j (.jump 46) []
      let failed ← go failed 46 46 (.jump 50) []
      reject p t failed 50
    let step ← go z 47 47 (.jump 30) []
    guard (carries step ([("_52",.limit),("_9",.pos),("_10",.advanced),
      ("_11",.increment),("_26",.window)] ++ fixed))

def decode (p : Program) (t : Data.Table) : Option Build := do
  let fields ← visit p t
  deletions p t
  return fields

def normal : Build := ⟨.first,.limit,.shifted⟩

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

theorem recognized : decode fn_copies data_fn_copies = some normal := by decide +kernel

end LinkPatch.Relax.Extracted
