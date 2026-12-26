import SystemLinkMeaningMap
import ShortConditions
import SystemLinkMeaningScriptFind
import LinkReferenceCommand
import LinkReferenceUnfold
import LinkReferenceSystemLimits

/-! Check that a file means what `Meaning.Means` says about a linker command. The arguments are files, `--` and those of the
linker. `own` stands for our own link. `FILE.parts` beside a file can have its linker's map, with a line for each input section: the file, the name, the
address and the size. The exit status is 0 if all files are right, and 3 if the claim is not about the command.

`--copies` before a good file and damaged copies checks the copies at the places of the good one.
`--flips SEED COUNT` before one file changes single bits of its loaded part and headers. For each change it asks the
statement, at the places of the good file, and the comparison. It prints the changes on which they disagree. -/
namespace SystemLink.Meaning
open LinkReference LinkReference.Command

/-- The places in a file, and the sections that it has besides the program. The search comes first. If the file does not mean
the program there, `FILE.parts` can have the sections of the linker's map. With `mapped`, only the map counts. -/
def locate (x : Image) (p : Selection) (freedom : Compare.Freedom) (path : String) (b : ByteArray) (mapped : Bool := false) : IO (Result (Places × List Section)) := do
  let searched : Result Places := do return found (← Compare.run (Compare.unloaded x b) b freedom) p
  if !mapped then if let .ok w := searched then if let .ok [] := failures p w b then return .ok (w,[])
  let parts := path ++ ".parts"
  if !(← System.FilePath.pathExists parts) then return searched.map (·,[])
  let parts := Parts.read (← IO.FS.readFile parts)
  let known := p.sections
  let names := p.enclosed
  let more := p.more parts
  let all := Std.HashSet.ofList more
  let extra := if p.options.gc then more.filter (p.spare known all names) else []
  return do return (← ofMap (p.grown extra) b parts,extra)

/-- The conditions that fail. If there are none, also those under which the short description follows. -/
def failuresOr (p : Selection) (w : Places) (b : ByteArray) (extra : List Section := []) : Result (List String) := do
  let failed ← failures p w b extra
  let c : Case := ⟨p.grown extra,w,← File.open b w.startup⟩
  if let some src := p.options.script then
    if !Plain src then return failed
    match c.courseOf src b with
    | .error e => return failed ++ [s!"script ({e})"]
    | .ok run => return ← failuresOf p src w run b extra
  if !failed.isEmpty then return failed
  return (Case.unusual c).map ("unusual "++·)

def judge (x : Image) (p : Selection) (freedom : Compare.Freedom) (path : String) : IO (Result (List String)) := do
  -- The search looks for constants in memory that the program can write, too. The check decides whether they may be there.
  let wide := {p with mixed := [(0,2^64)]}
  if path == "own" then
    return do
      let b ← x.emit
      failuresOr p (ofLayout x p (← View.read b x.machine x.startup) b) b
  let b ← IO.FS.readBinFile path
  let judged := fun (r : Result (Places × List Section)) => r >>= fun (w,extra) => failuresOr p w b extra
  let first := judged (← locate x wide freedom path b)
  -- What a script says is about all sections in the file, and a map has them.
  if p.options.script.isSome && !(first matches .ok []) then
    let second := judged (← locate x wide freedom path b true)
    if second matches .ok [] then return second
  return first

/-- Copies of one file with some damage, at the places of that file, so that the statement itself has to refuse them. -/
def judgeCopies (x : Image) (p : Selection) (freedom : Compare.Freedom) (good : String) (paths : List String) : IO (List (String × Result (List String))) := do
  match ← locate x p freedom good (← IO.FS.readBinFile good) with
  | .error e => return paths.map (·,.error e)
  | .ok (w,extra) => paths.mapM fun (path : String) => return (path,failures p w (← IO.FS.readBinFile path) extra)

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
