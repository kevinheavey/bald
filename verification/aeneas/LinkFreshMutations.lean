import LinkFreshControl

/-! Negative controls for the static projection. These run after the kernel
has checked paths over the original generated programs. -/
open LinkReference.Fresh.Control LinkLayout Aeneas.Control.Data

private def replace (f : Body) (pc : Nat) (dst : String) (value : Rhs) : IO Body := do
  let some old := f.data.row? pc | throw (IO.userError s!"missing bb{pc}")
  let some rhs := at? f.data pc dst | throw (IO.userError s!"no unique write to {dst} in bb{pc}")
  if rhs == value then throw (IO.userError s!"unchanged operand {dst} in bb{pc}")
  let row := old.map fun w => if w.place == dst then {w with value} else w
  return { f with data := f.data.withRow pc row }

private def reject (k : Kind) (f g : Body) (zero := false) : IO Unit := do
  if recover f g (route k) zero == expected k then
    throw (IO.userError s!"insensitive to a change on {repr k}, zero={zero}")

def main : IO Unit := do
  reject .pc32 (← replace caller 0 "_5" (.use (.copy "_2.sym_idx" .usize))) basic
  reject .pc32 (← replace caller 467 "_246" (.use (.bool true))) basic
  reject .abs64 caller (← replace basic 7 "_25" (.use (.copy "_14" .i64)))
  reject .abs64 caller (← replace basic 9 "_28" (.use (.copy "_11" .usize)))
  reject .pc64 caller (← replace basic 29 "_59" (.call "core::num::{i64}::wrapping_add"
    [.move "_60" .i64,.move "_63" .i64]))
  reject .abs32 caller (← replace basic 37 "_73" (.binary .gt (.move "_76" .u64) (.move "_74" .u64)))
  reject .signed32 caller (← replace basic 59 "_96" (.use (.copy "_13" .i64)))
  reject .pc32 caller (← replace basic 139 "_211" (.use (.copy "_13" .i64)))
  reject .plt32 caller (← replace basic 110 "_164" (.use (.copy "_14" .i64))) true
  reject .plt32 caller (← replace basic 149 "_228" (.use (.copy "_11" .usize)))
  for (k,pc) in [(Kind.pc32,82),(.abs32,37),(.signed32,61),(.pc32,140)] do
    let some b := block basic pc | throw (IO.userError s!"missing bb{pc}")
    let .switch test [(x,a),(y,c)] rest := b.exit | throw (IO.userError s!"not binary at bb{pc}")
    let changed := {b with exit := .switch test [(x,c),(y,a)] rest}
    reject k caller {basic with program := basic.program.set! pc (some changed)}
  IO.println "Rejected 10 operand changes and 4 reversed branches in fresh relocation handling."
