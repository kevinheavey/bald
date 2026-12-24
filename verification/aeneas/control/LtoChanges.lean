import LtoDecision

/-! Every normal block must be consumed. Swapping destinations of the
first and last arms of each switch must change an answer at a cut for
some valuation of the predicates and discriminants in that region. -/
open Aeneas.Control Aeneas.Control.Branches Control_bald_lto_resolution
open LtoDecision

private abbrev T := Tree Query Answer

private def parts : List Part := [
  defined, lost, exclude, script, reference, overrideRef, route, routeRef, routeDef,
  noRef, irRef, noDef, nativeDef, irDef, hidden, exportStart, exportEnd, prevail, exports, otherIR]

private def flags : T → List String
  | .leaf _ => []
  | .branch (.flag k) y n => k :: (flags y ++ flags n)
  | .branch _ y n => flags y ++ flags n

private def distinguishes (a b : T) : Bool := Id.run do
  if a == b then return false
  let names := (flags a ++ flags b).eraseDups
  for mask in [:2^names.length] do
    let f := fun k => mask.testBit (names.idxOf k)
    for x in [:6] do
      for y in [:4] do
        let g := fun k => if k == "tag" then y else x
        if a.eval (ask f g) id != b.eval (ask f g) id then return true
  return false

private def change (e : Exit) : Option Exit := do
  let .switch test ((k,x) :: rest) other := e | none
  match other with
  | some y => return .switch test ((k,y) :: rest) (some x)
  | none =>
    let (l,y) :: mid := rest.reverse | none
    return .switch test ((k,y) :: mid.reverse ++ [(l,x)]) none

def main : IO Unit := do
  let p := fn_resolve
  let some base := parts.mapM (recover p) | throw (IO.userError "incomplete LTO projection")
  let mut branches := 0
  let mut blocks := 0
  for pc in [:p.size] do
    let some block := p[pc]! | continue
    blocks := blocks + 1
    if (parts.mapM (recover (p.set! pc none))).isSome then
      throw (IO.userError s!"unobserved block bb{pc}")
    if let .switch .. := block.exit then
      let some e := change block.exit | throw (IO.userError s!"invalid switch bb{pc}")
      let alt := p.set! pc (some { block with exit := e })
      let some trees := parts.mapM (recover alt) | throw (IO.userError s!"lost decision at bb{pc}")
      unless (base.zip trees).any (fun (a,b) => distinguishes a b) do
        throw (IO.userError s!"insensitive to switch bb{pc}")
      branches := branches + 1
  unless blocks == 156 && branches == 52 do
    throw (IO.userError s!"unexpected LTO graph size {blocks}, {branches}")
  IO.println s!"LTO resolution covers {blocks} blocks and distinguishes {branches} reversed switches"
