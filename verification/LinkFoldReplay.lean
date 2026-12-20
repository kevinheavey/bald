import LinkFold
import LinkUnwind

open LinkObjects LinkObjects.Placement LinkObjects.Fold LinkPlan Relr.Elf Relr.Elf.Objects

local instance (x y : Piece) : Decidable (x.apart y) := by unfold Piece.apart; infer_instance
local instance (x y : Piece) : Decidable (x.same y) := by unfold Piece.same; infer_instance

private structure Frame where
  job : Job
  out : Output

private def part (s : Frame) (name : String) : ResultOf Piece := do
  let some d := oracle s.job.source.input (key (name.toList.map Char.toNat))
    | throw s!"missing symbol {name}"
  let [p] := (pieces s.job s.out.layout).filter (fun x => x.base.id == d.sectionId)
    | throw "missing or ambiguous owner"
  need (d.value == 0) "expected section label"
  return p

-- Every reported proposal refers to a real owner in the preceding image.
-- A shared placement can be tried and abandoned. An accepted pin has to
-- match the next image in both coordinates, including its full extent.
private def decision (prior now : Frame) (line : String) : ResultOf (Bool × Bool) := do
  let ["BALD_PLACE",route,sectionName,addr,len] := line.splitOn " " | throw "bad placement row"
  let name := if sectionName == ".text" then "_start" else
    if sectionName == ".data" then "addresses" else (sectionName.drop 6).toString
  need (sectionName == ".text" || sectionName == ".data" || sectionName.startsWith ".text.")
    "bad section name"
  let x ← part prior name
  let y ← part now name
  let sharing := aliases (pieces prior.job prior.out.layout) x
  need (route == (if sharing then "shared" else "pin") &&
    addr.toNat? == some x.base.address && len.toNat? == some x.size && x.size == y.size)
    "incorrect pin or sharing claim"
  if x.same y then return (sharing,false)
  need (sharing && decide (x.apart y) &&
    Relr.Store.read prior.out.image.bytes x.base.file x.size !=
    Relr.Store.read now.out.image.bytes y.base.file y.size) "unexplained placement change"
  return (true,true)

private def corrupt (b : ByteArray) (i : Nat) := b.set! i (b.get! i ^^^ 1)

private def controls (s : Frame) (b cache side : ByteArray) : ResultOf Unit := do
  let p ← part s "a2"
  let table ← part s "addresses"
  let entry ← part s "_start"
  let f ← readInfoAs 8 2 b
  let some st := f.sections[f.table]? | throw "missing output symtab"
  let some idx := f.symbols.toList.findIdx? (fun sym => sym.name == "a2".toList.map Char.toNat)
    | throw "missing a2"
  let off := st.start + idx*24
  let missing := (List.range 4).foldl (fun buf i => buf.set! (off+i) 0) b
  let recovered ← Fold.audit s.job missing
  need (recovered.layout == s.out.layout) "address table did not recover absent name"
  -- Relocated tail jump, shared body, symbol, call, pointer, then the
  -- same pointer and call when there is no symbol to consult.
  for damaged in [corrupt b (p.base.file+6),corrupt b p.base.file,corrupt b (off+8),
      corrupt b (entry.base.file+17), corrupt b (table.base.file+16),
      corrupt missing (table.base.file+16), corrupt missing (entry.base.file+17)] do
    need ((Fold.audit s.job damaged).toOption.isNone) "accepted corrupted shared code or reference"
  need ((held cache (corrupt side 8)).toOption.isNone) "accepted stale fold record"
  let ranges ← held cache side
  need (!inventory s.job s.out ranges.tail && !inventory s.job s.out (ranges ++ ranges))
    "accepted missing or duplicate held extent"
  let shifted := {p with base := {p.base with id := p.base.id+1, file := p.base.file+1}}
  let different := {p with base := {p.base with id := p.base.id+1, address := p.base.address+1}}
  let alias := {p with base := {p.base with id := p.base.id+1}}
  need (decide (¬ Safe (fun _ => true) [p,shifted] ∧ ¬ Safe (fun _ => true) [p,different] ∧
    ¬ Safe (fun _ => false) [p,alias])) "accepted partial overlap or mutable alias"

def main (args : List String) : IO Unit := do
  let mut first := none
  let mut prior := none
  let mut pins := 0
  let mut sharedTries := 0
  let mut moved := 0
  let mut total := 0
  for path in args do
    let dir := System.FilePath.mk path
    let read := fun (s : String) => IO.FS.readBinFile (dir / s)
    let inputs ← ["entry.o","a.o","b.o"].mapM read
    let job ← IO.ofExcept (parseInputs inputs [] false none)
    let b ← read "out"
    let fresh ← read "fresh"
    let o ← IO.ofExcept (Fold.audit job b)
    let ref ← IO.ofExcept (Fold.audit job fresh)
    IO.ofExcept (Unwind.audit inputs job o.layout b)
    IO.ofExcept (Unwind.audit inputs job ref.layout fresh)
    unless logical job o == logical job ref do throw (IO.userError "stale logical observations")
    total := total + (claims job o.layout).length
    let current : Frame := ⟨job,o⟩
    let cache ← read "cache"
    let side ← read "cache.elf-folds"
    let ranges ← IO.ofExcept (held cache side)
    let events := (← IO.FS.readFile (dir / "decisions")).splitOn "\n" |>.filter (!·.isEmpty)
    let initial := first.getD current
    unless inventory initial.job initial.out ranges && ranges.length == 2 &&
        decide (Retained initial.job initial.out job o) do throw (IO.userError "lost protected owner")
    if let some prev := prior then
      let results ← IO.ofExcept (events.mapM (decision prev current))
      let tries := (results.filter Prod.fst).length
      let splits := (results.filter Prod.snd).length
      unless splits < tries && tries < results.length do throw (IO.userError "missing pin or shared body")
      unless (decision prev current "BALD_PLACE shared .text.a2 0 10").toOption.isNone &&
        (decision prev current "BALD_PLACE pin .text.a2 0 10").toOption.isNone do
        throw (IO.userError "accepted wrong prior address")
      pins := pins + results.length - tries
      sharedTries := sharedTries + tries
      moved := moved + splits
    else
      unless events.isEmpty do throw (IO.userError "unexpected seed decisions")
      IO.ofExcept (controls current b cache side)
      first := some current
    prior := some current
  unless args.length == 4 && moved == 1 do throw (IO.userError "expected one observed split")
  IO.println s!"ICF checked {total} logical fields, {pins} pins, {sharedTries} shared attempts, {moved} split."
