import Wrap

/-! Run the actual archive decision including the published names. -/
open Aeneas Aeneas.Std Result wrap
namespace Wasm.WrapCases

def checker : core.ops.function.FnOnce Unit Str Bool :=
  ⟨fun _ s => ok (decide (s = toStr "x"))⟩

def exercise (requests selected : List String)
    (fit : requests.length ≤ Std.Usize.max := by scalar_tac)
    (room : selected.length ≤ Std.Usize.max := by scalar_tac) : Option (Bool × List String) :=
  let w : WrapResolution := ⟨⟨Slice.from requests fit,0⟩,alloc.vec.Vec.from selected room⟩
  let r : Result (Bool × List String) := do
    let (advanced,v) ← WrapResolution.next checker w ()
    let final ← WrapResolution.finish v
    let names ← ResolvedWraps.names final
    ok (advanced,names.val)
  match r.match with
  | .ok p => some p
  | _ => none

def WrapReal := exercise ["__real_x"] ["x"]
def WrapAlias := exercise ["__wrap_x"] ["x"]
def WrapUnder := WrapReal
def WrapMatch := WrapAlias
def WrapPresent := exercise ["x"] []
def WrapQuery := exercise ["__real_x"] []
def WrapEither := WrapAlias
def WrapAppend := WrapPresent
def WrapPast := exercise [] ["x"]
def WrapStep := WrapPresent
def WrapFinish := WrapPresent

end Wasm.WrapCases
