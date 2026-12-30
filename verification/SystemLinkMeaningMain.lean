import SystemLinkMeaningLimits
import SystemLinkMeaningMap
import ShortLoaderConditions
import SystemLinkMeaningScriptFind
import LinkReferenceDriver
import LinkReferenceAssertionWords
import LinkReferenceUnfold
import LinkReferenceSystemLimits

/-! Check that a file means what `Meaning.Means` says about a linker command. The arguments are files, `--` and those of the
linker. `own` stands for our own link. `FILE.parts` beside a file can have its linker's map, with a line for each input section: the file, the name, the
address and the size. The exit status is 0 if all files are right, and 3 if the claim is not about the command.

`--runs SCRIPT` before one file tries all runs of another script, where the addresses are some that the file has anyway, also with an empty section between two
statements that has the name of one of the script. It shows what the statement itself refuses, since the search finds only one run. This is for small files.

`--copies` before a good file and damaged copies checks the copies at the places of the good one.
`--flips SEED COUNT` before one file changes single bits of its loaded part and headers. For each change it asks the
statement, at the places of the good file, and the comparison. It prints the changes on which they disagree. -/
namespace SystemLink.Meaning
open LinkReference LinkReference.Command
open Scripted (mergesInto)

/-- The places in a file, and the sections that it has besides the program. The search comes first. If the file does not mean
the program there, `FILE.parts` can have the sections of the linker's map. With `mapped`, only the map counts. -/
def locate (x : Image) (p : Selection) (freedom : Compare.Freedom) (path : String) (b : ByteArray) (mapped : Bool := false) : IO (Result (Places × List Section)) := do
  let searched : Result Places := do return found (← Compare.run (Compare.unloaded x b) b freedom) p
  if !mapped then if let .ok w := searched then if let .ok [] := faults p w b then return .ok (w,[])
  let parts := path ++ ".parts"
  if !(← System.FilePath.pathExists parts) then return searched.map (·,[])
  let parts := Parts.read (← IO.FS.readFile parts)
  let known := p.sections
  let names := p.enclosed
  let more := p.more parts
  let all := Std.HashSet.ofList more
  let extra := if p.options.gc then more.filter (p.spare known all names) else []
  return do return (← ofMap (p.grown extra) b parts,extra)

/-- Distinguish a failed search for a script run from failed conditions of a run we found. -/
inductive Diagnosis where
  | checked (failed : List String)
  | noRun (failed : List String) (why : String)

def Diagnosis.report : Diagnosis → List String
  | .checked failed => failed
  | .noRun failed why => failed ++ [s!"script ({why})"]

/-- A map can supply missing input sections and establish that the script was followed,
even when another condition fails. Report all failures of that run. -/
def withMap (first second : Result Diagnosis) : Result Diagnosis :=
  match first, second with
  | _, .ok (.checked []) => second
  | .ok (.noRun [] _), .ok (.checked failed) => if failed.contains "script" then first else second
  | _, _ => first

/-- The map can improve a diagnosis, but only a successful check can clear a failure. -/
theorem withMap_ok (first second : Result Diagnosis) :
    withMap first second = .ok (.checked []) ↔ first = .ok (.checked []) ∨ second = .ok (.checked []) := by
  unfold withMap
  split <;> simp_all
  split <;> simp_all

#print axioms withMap_ok

example : withMap (.ok (.noRun [] "section .text")) (.ok (.checked ["stack traces"])) =
    .ok (.checked ["stack traces"]) := rfl

example : withMap (.ok (.noRun [] "section .text")) (.ok (.checked ["stack traces", "script"])) =
    .ok (.noRun [] "section .text") := rfl

example : withMap (.ok (.noRun ["sections"] "section .text")) (.ok (.checked ["stack traces"])) =
    .ok (.noRun ["sections"] "section .text") := rfl

/-- The conditions that fail. If there are none, also those under which the short description follows. -/
def diagnose (p : Selection) (w : Places) (b : ByteArray) (extra : List Section := []) : Result Diagnosis := do
  -- A script can put `_end` anywhere.
  let failed ← if p.options.script.isSome then failures p w b extra else faults p w b extra
  let c : Case := ⟨p.grown extra,w,← File.open b w.startup⟩
  if let some src := p.options.script then
    if !Supported src then return .checked failed
    match c.courseOf src b with
    | .error e => return .noRun failed e
    | .ok run => return .checked (← failuresOf p src w run b extra)
  if !failed.isEmpty then return .checked failed
  return .checked ((Case.unusual c ++ (Case.asking c).filterMap fun t => if t.2 then none else some t.1).map ("unusual "++·))

def judge (x : Image) (p : Selection) (freedom : Compare.Freedom) (path : String) : IO (Result (List String)) := do
  -- The search looks for constants in memory that the program can write, too. The check decides whether they may be there.
  let wide := {p with mixed := [(0,2^64)]}
  if path == "own" then
    return do
      let b ← x.emit
      return (← diagnose p (ofLayout x p (← View.read b x.machine x.startup) b).paired b).report
  let b ← IO.FS.readBinFile path
  let judged := fun (r : Result (Places × List Section)) => r >>= fun (w,extra) => diagnose p w b extra
  let first := judged (← locate x wide freedom path b)
  -- What a script says is about all sections in the file, and a map has them.
  if p.options.script.isSome && !(first matches .ok (.checked [])) then
    let second := judged (← locate x wide freedom path b true)
    return (withMap first second).map Diagnosis.report
  return first.map Diagnosis.report

/-- Copies of one file with some damage, at the places of that file, so that the statement itself has to refuse them. -/
def judgeCopies (x : Image) (p : Selection) (freedom : Compare.Freedom) (good : String) (paths : List String) : IO (List (String × Result (List String))) := do
  match ← locate x p freedom good (← IO.FS.readBinFile good) with
  | .error e => return paths.map (·,.error e)
  | .ok (w,extra) => paths.mapM fun (path : String) => do
    let b ← IO.FS.readBinFile path
    return (path,if p.options.script.isSome then (diagnose p w b extra).map Diagnosis.report else faults p w b extra)

/-- All lists of rooms with these addresses that the statements accept one by one. -/
def Case.ways (c : Case) (x : Scripted.Context) (left : List Scripted.Member) (known : List Nat) (names : List String) :
    Nat → Relr.Dynamic.Script.Env → List Scripted.Step → Bool → List (List Room)
  | 0, _, _, _ => []
  | _+1, _, [], _ => [[]]
  | fuel+1, e, s::steps, strayed =>
    let go := fun (r : Room) => match c.statement x e r s with
      | some e => (c.ways x left known names fuel e steps strayed).map (r::·)
      | none => []
    let here := match s with
      | .output o parts =>
        let more := left.filter (mergesInto o <| ownName ·)
        let count := (parts.filter (· matches .members _)).length
        let dots := (List.range count).foldl (init := [[]]) fun all _ => all.flatMap fun ds => (known.filter fun d => (ds.getLast?).all (· ≤ d)).map (ds ++ [·])
        known.flatMap fun addr => (known.filter (addr ≤ ·)).flatMap fun stop =>
          let dots := dots.filter (·.all fun d => addr ≤ d && d ≤ stop)
          [1,2,4,8,16,32].flatMap fun align => dots.flatMap fun dots => go {addr, align, dots, more, stop}
      | _ => go {}
    here ++ if strayed then [] else names.flatMap fun name =>
      let r : Room := {stray := some name, addr := e.dot, stop := e.dot}
      match c.aside x e r name with
        | some e => (c.ways x left known names fuel e (s::steps) true).map (r::·)
        | none => []

/-- The runs of this script among these that the statement accepts for the file. -/
def runs (x : Image) (p : Selection) (freedom : Compare.Freedom) (script path : String) : IO (Result (Nat × Nat)) := do
  let b ← IO.FS.readBinFile path
  let text ← IO.FS.readFile script
  let located ← locate x p freedom path b
  return do
    let src ← Scripted.read text
    let some first := p.options.script | throw "no script"
    let (w,extra) ← located
    let c : Case := ⟨p.grown extra,w,← File.open b w.startup⟩
    let run ← c.courseOf first b
    let (steps,left) := c.shares src
    let ctx : Scripted.Context := {steps, banks := src.banks, page := c.options.pageSize, relro := c.options.relro, inputs := [], tlsAlign := 1}
    let start := fun (final : Relr.Dynamic.Script.Later) => {Relr.Dynamic.Script.initial false src.banks with page := ctx.page, headers := run.headers, later := some final}
    let known := (run.rooms.flatMap fun r => r.addr::r.stop::r.dots).eraseDups
    let names := steps.filterMap fun | .output o _ => some o.name | _ => none
    let all := c.ways ctx left known names (2*steps.length+2) (start run.final) steps false
    let good ← all.filterM fun rooms => do
      -- The sections and names at the end of the run, which expressions can read before.
      let mut (final,e) := (run.final,start run.final)
      for _ in [0,1,2] do
        e := start final
        for (r,s) in paired rooms steps do
          e := ((match s with | some s => c.statement ctx e r s | none => c.aside ctx e r (r.stray.getD ""))).getD e
        final := ⟨e.symbols,e.sections⟩
      return (← failuresOf p src w ⟨rooms,final,run.headers⟩ b extra).isEmpty
    return (all.length,good.length)
where
  paired : List Room → List Scripted.Step → List (Room × Option Scripted.Step)
    | r::rooms, steps => if r.stray.isSome then (r,none)::paired rooms steps else (r,steps.head?)::paired rooms steps.tail
    | [], _ => []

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
    let ours := match faults p w changed with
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
    let (inv,raw) := LinkReference.Invocation.checker (rest.drop 1)
    let s ← inv.interpret raw
    let (x,_,notes) ← LinkReference.System.plan s.job.unfolded LinkReference.Assertion.words
    let p := Selection.ofPlan x.plan notes.named
    let freedom := ⟨s.job.folding,false⟩
    if let ["--flips",seed,count,path] := files then return ← flips x p freedom seed.toNat! count.toNat! path
    if let ["--runs",script,path] := files then
      match ← runs x p freedom script path with
      | .ok (all,good) => IO.println s!"{good} of {all} runs accepted"; return 0
      | .error e => IO.println s!"unknown {path}: {e}"; return 1
    -- The claim leaves such a link out.
    let (_,_,inputs) ← LinkReference.System.opened s.job LinkReference.Assertion.words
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
