import LinkWindowOperands

/-! Follow the normal edges of the extracted graph. At a branch,
symbolically execute both arms through their join. Project the actual
tests, two slice ranges and next cursor as a per-iteration rule. -/
namespace LinkPatch.Extracted
open Aeneas.Control Control_bald_output_patch_windows

structure Copy where
  test : Bound × Bound
  dst : Span
  src : Span
  deriving DecidableEq, Repr

structure Rule where
  initial : Bound
  window : Copy
  copied : Bound
  skipped : Bound
  tail : Copy
  deriving DecidableEq, Repr

private def result : Op → Option String
  | .call p _ | .assign p _ => some p
  | _ => none

/-- All calls and assignments on the path must have matching data
rows. Every exit, even the one on a no-copy path, must match. -/
def path (p : Program) (t : Data.Table) (s : Symbols) (lo hi : Nat) (exit : Exit) :
    Option Symbols := do
  let mut ctx := s
  for pc in [lo:hi+1] do
    let some b ← p[pc]? | none
    let row ← t.row? pc
    guard ((b.ops.mapM result) = some (row.map (·.place)))
    guard (b.exit = (if pc = hi then exit else .jump (pc+1)))
    ctx ← row.foldlM step ctx
  return ctx

private def branch (place : String) (yes no : Nat) :=
  Exit.switch (.value ("move " ++ place)) [("true",yes),("false",no)] none

private def cursor (s : Symbols) : Option Bound := do
  let .num n ← s.env.lookup "_23" | none
  return n

private def copy (test s : Symbols) (cond : String) : Option Copy := do
  let .less x y ← test.env.lookup cond | none
  let [(dst,src)] := s.copies | none
  return ⟨(x,y),dst,src⟩

private def back (s : Symbols) : Option Bound := do
  let .iter ← s.env.lookup "_28" | none
  let .out ← s.env.lookup "_1" | none
  let .patch ← s.env.lookup "_2" | none
  cursor s

def decode (p : Program) (t : Data.Table) : Option Rule := do
  let some assertion ← p[3]? | none
  guard (assertion.exit = branch "_13" 4 29)
  let initial ← path p t {env := args} 4 7 (.jump 8)
  guard initial.copies.isEmpty
  let init ← back initial
  let invariant : Symbols := {env := ("_23",.num .cursor)::("_28",.iter)::args}
  let top ← path p t invariant 8 9 (.switch (.variant "_29")
    [("core::option::Option::None",10),("core::option::Option::Some",19)] none)
  let .step ← top.env.lookup "_29" | none
  let test ← path p t top 19 19 (branch "_34" 20 25)
  let write ← path p t test 20 24 (.jump 26)
  let skip ← path p t test 25 25 (.jump 26)
  let yes ← path p t write 26 26 (.jump 8)
  let no ← path p t skip 26 26 (.jump 8)
  guard no.copies.isEmpty
  let finalTest ← path p t top 10 11 (branch "_55" 12 17)
  let suffix ← path p t finalTest 12 16 (.jump 18)
  let empty ← path p t finalTest 17 17 (.jump 18)
  let done ← path p t suffix 18 18 .ret
  let other ← path p t empty 18 18 .ret
  guard other.copies.isEmpty
  return ⟨init,← copy test yes "_34",← back yes,← back no,← copy finalTest done "_55"⟩

def normal : Rule :=
  ⟨.zero,⟨(.cursor,.first),⟨.cursor,.first⟩,⟨.cursor,.first⟩⟩,.stop,.stop,
    ⟨(.cursor,.size),⟨.cursor,.size⟩,⟨.cursor,.size⟩⟩⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem decoded : decode fn_copy data_fn_copy = some normal := by decide +kernel

end LinkPatch.Extracted
