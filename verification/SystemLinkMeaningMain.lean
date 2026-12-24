import SystemLinkMeaningFind
import LinkReferenceCommand
import LinkReferenceUnfold
import LinkReferenceSystemLimits

/-! Check that a file means what `Meaning.Means` says about a linker command. The arguments are files, `--` and those of the
linker. `own` stands for our own link. The exit status is 0 if all files are right, and 3 if the claim is not about the command.

`--copies` before a good file and damaged copies checks the copies at the places of the good one.
`--flips SEED COUNT` before one file changes single bits of its loaded part and headers. For each change it asks the
statement, at the places of the good file, and the comparison. It prints the changes on which they disagree. -/
namespace SystemLink.Meaning
open LinkReference LinkReference.Command

def judge (x : Image) (p : Selection) (freedom : Compare.Freedom) (path : String) : IO (Result (List String)) := do
  if path == "own" then
    return do
      let b ← x.emit
      failures p (ofLayout x p (← View.read b x.machine x.startup) b) b
  let b ← IO.FS.readBinFile path
  let y := Compare.unloaded x b
  return do failures p (found (← Compare.run y b freedom) p) b

/-- Copies of one file with some damage, at the places of that file, so that the statement itself has to refuse them. -/
def judgeCopies (x : Image) (p : Selection) (freedom : Compare.Freedom) (good : String) (paths : List String) : IO (List (String × Result (List String))) := do
  let b ← IO.FS.readBinFile good
  match Compare.run (Compare.unloaded x b) b freedom with
  | .error e => return paths.map (·,.error e)
  | .ok a => paths.mapM fun (path : String) => return (path,failures p (found a p) (← IO.FS.readBinFile path))

/-- A linear congruential generator is random enough here. -/
def next (seed : Nat) : Nat := (seed*6364136223846793005+1442695040888963407) % 2^64

def flips (x : Image) (p : Selection) (freedom : Compare.Freedom) (seed count : Nat) (path : String) : IO UInt32 := do
  let b ← IO.FS.readBinFile path
  let x := Compare.unloaded x b
  let a ← IO.ofExcept (Compare.run x b freedom)
  let w := found a p
  let some stop := (a.view.segments.map fun s => s.offset+s.filesz).max? | return 1
  let mut (seed,both,neither,odd) := (next seed,0,0,0)
  for _ in [:count] do
    seed := next seed
    let at_ := seed / 2^20 % stop
    let bit := seed / 2^10 % 8
    let changed := b.set! at_ (b[at_]! ^^^ (2^bit).toUInt8)
    let ours := match failures p w changed with
      | .ok [] => none
      | .ok reasons => some (", ".intercalate reasons)
      | .error e => some e
    let theirs := match Compare.run x changed freedom with
      | .ok _ => none
      | .error e => some e
    match ours, theirs with
    | some _, some _ => both := both+1
    | none, none => neither := neither+1
    | _, _ =>
      odd := odd+1
      IO.println s!"0x{String.ofList (Nat.toDigits 16 at_)} bit {bit}: statement {ours.getD "accepts"}; comparison {theirs.getD "accepts"}"
  IO.println s!"{both} refused by both, {neither} accepted by both, {odd} open"
  return 0

end SystemLink.Meaning

open SystemLink.Meaning LinkReference.Command in
def main (args : List String) : IO UInt32 := do
  try
    let (files,rest) := args.span (· != "--")
    let s ← interpret (rest.drop 1)
    let (x,_,notes) ← LinkReference.System.plan s.job.unfolded
    let p := Selection.ofPlan x.plan notes.named
    let freedom := ⟨s.job.folding,false⟩
    if let ["--flips",seed,count,path] := files then return ← flips x p freedom seed.toNat! count.toNat! path
    -- The claim leaves such a link out.
    let (_,_,inputs) ← LinkReference.System.opened s.job
    if let some why := LinkReference.System.beyond inputs p then
      if files != ["own"] then IO.println s!"outside: {why}"; return 3
    let mut bad := 0
    let results ← match files with
      | "--copies" :: good :: paths => judgeCopies x p freedom good paths
      | _ => files.mapM fun (path : String) => return (path,← judge x p freedom path)
    for (path,result) in results do
      match result with
      | .ok [] => IO.println s!"means {path}"
      | .ok failed => IO.println s!"differs {path}: {", ".intercalate failed}"; bad := 1
      | .error e => IO.println s!"unknown {path}: {e.replace "\n" " "}"; bad := 1
    return bad
  catch e =>
    IO.eprintln s!"link-reference: {e}"
    return 2
