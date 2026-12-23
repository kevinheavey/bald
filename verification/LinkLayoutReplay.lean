import LinkLayoutThunk

/-!
Replay the real candidate and fresh images in link_history.py. Each row
supplies an ELF path and fields recovered from symbol and segment tables.
The actual file is never used as input to its own Lean repair.
-/
open LinkLayout

private def kind : String → Option Kind
  | "pc32" => some .pc32
  | "plt32" => some .plt32
  | "abs64" => some .abs64
  | "abs32" => some .abs32
  | "signed32" => some .signed32
  | "pc64" => some .pc64
  | "literal" => some .literal
  | _ => none

private def fields : List String → Option (List Field)
  | [] => some []
  | k::p::v::s::a::rest => do
    let f := Field.mk (← kind k) (← p.toNat?) (← v.toNat?) (← s.toNat?) (← a.toInt?)
    return f :: (← fields rest)
  | _ => none

private def probe (fs : List Field) (b j : String) : Option Probe := do
  let _::call::_::_::ptr::rel::_ := fs | none
  return ⟨call.file-1, call.place-1, ptr.file, ptr.place, rel.file, rel.place, ptr.target, call.target,
    ← b.toNat?, ← j.toNat?⟩

private def probes (fs : List Field) : List String → Option (List Probe)
  | [extra] => do
    let [a,b,c,d] := extra.splitOn " " | none
    return [← probe fs a b, ← probe (fs.drop 6) c d]
  | _ => none

private def load (line : String) : IO (Image × Nat) := do
  let row::metadata := line.trimAscii.toString.splitOn " | " | throw (IO.userError "missing row")
  let path::tokens := row.splitOn " " | throw (IO.userError "missing image")
  let some (f::fs) := fields tokens | throw (IO.userError s!"missing fields for {path}")
  let some ps := probes (f::fs) metadata | throw (IO.userError s!"invalid probes in {path}")
  let data ← IO.FS.readBinFile path
  let img : Image := ⟨data.size, f::fs, fun i => if h : i < data.size then data[i].toNat else 0⟩
  unless Valid img do throw (IO.userError s!"invalid layout or stale fields in {path}")
  let checked := {img with fields := img.fields ++ (ps.flatMap Probe.extra).eraseDups}
  unless Coherent checked ps do throw (IO.userError s!"inconsistent entry or thunk in {path}")
  return (img, (ps.map Probe.jump |>.eraseDups.filter (· != 0)).length)

private def observations (img : Image) :=
  img.fields.map fun f => (f.kind, observe img f)

def main : IO Unit := do
  let input ← IO.getStdin
  let mut old : Image := ⟨0, [], fun _ => 0⟩
  let mut jumps := 0
  let mut pairs := 0
  let mut writes := 0
  let mut total := 0
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let (cand, a) ← load line
    let (ref, b) ← load (← input.getLine)
    jumps := jumps + a + b
    let some built := fresh ref.size ref.fields | throw (IO.userError "fresh refused")
    let some next := repair old cand.size cand.fields | throw (IO.userError "repair refused")
    unless observations cand == observations ref && observations next == observations built do
      throw (IO.userError s!"different observations at {pairs}")
    unless Valid next && Valid built do throw (IO.userError "generated field mismatch")
    writes := writes + (LinkLayout.writes (reuse old) cand.fields).length
    total := total + cand.fields.length
    old := cand
    pairs := pairs + 1
  if pairs == 0 then throw (IO.userError "no image pairs")
  IO.println s!"Verified {pairs} pairs of x86-64 images, {total} fields, {jumps} near jumps, {writes} Lean field writes."
