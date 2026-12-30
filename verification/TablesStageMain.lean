import TablesStageJoin
import SystemLinkMeaningFind
import LinkReferenceCommand
import LinkReferenceUnfold
import LinkReferenceSystemLimits

/-! Check the dynamic tables of finished files against `Stages.Wanted.Says`. The arguments are a file, damaged copies of it, `--` and the
arguments of the linker. What the tables have to say comes from the good file at its places, and `Meaning.Means` judges the same bytes
beside it, as far as it is about these tables.
`--flips SEED COUNT` before the file also changes single bits of the tables. -/
namespace SystemLink.Meaning
open LinkReference LinkReference.Command Stages

/-- The conditions of `Means` about the dynamic tables. -/
def ofTables (c : Case) : List (String × Bool) := [("dynamic section",c.directory),("dynamic names",c.spelled),("loader flags",c.manners && c.understood),
  ("exports",c.exports),("dynamic symbols",c.requests && c.versioned),("copied variables",c.aliases),("hash tables",c.hashed)]

def failed (parts : List (String × Bool)) : List String := (parts.filter (!·.2)).map (·.1)

structure Good where
  program : Selection
  places : Places
  segments : List Relr.Mapping.Segment
  dynamic : Relr.Mapping.Segment
  wanted : Wanted
  rows : Rows

def ours (g : Good) (b : ByteArray) : List String := match LoadedTables.read b g.segments g.dynamic with
  | .ok t => failed (g.wanted.parts g.rows t)
  | .error e => [e]

def theirs (g : Good) (b : ByteArray) : List String := match File.open b g.places.startup with
  | .ok f => failed (ofTables ⟨g.program,g.places,f⟩)
  | .error e => [e]

/-- What the lists have to contain, so that nothing of the good file goes unnoticed. -/
def gaps (c : Case) (r : Rows) : List String :=
  let known := r.offers ++ r.copies ++ r.requests
  (if r.offers.length != ((exportable c.options c.link).filter fun k => (c.places.row[k]?).isSome).length || (exported c.options c.link).any fun k => (c.places.row[k]?).isNone then ["an exported name without a symbol"] else []) ++
  (failed c.wanted.1.limits).map ("limits: " ++ ·) ++
  (((c.wanted.1.copies.filterMap (·.version) ++ c.wanted.1.requests.filterMap (·.version)).filter fun v => !c.link.source.libraries.any fun l =>
    letters l.soname == v.1 && l.versions.any (letters · == v.2)).take 3).map (fun v => s!"no library defines version {ofLetters v.2}") ++
  ((c.view.entries.filter fun e => e.row != 0 && !known.contains e.row).take 3).map fun e => s!"unexplained symbol {e.row}"

def show_ (xs : List String) : String := if xs.isEmpty then "accepts" else ", ".intercalate xs

/-- The bytes of the tables, by the tags that lead to them. -/
def zones (g : Good) (t : LoadedTables) : List (Nat × Nat) :=
  let place := fun (tag size : Nat) => ((t.tag tag).bind fun a => t.view.offset t.bytes a 1).toList.map fun p => (p,size)
  let hash := (t.tag 0x6ffffef5).elim 0 fun a => ((t.view.offset t.bytes a 16).map fun p =>
    16+8*Relr.Elf.number t.bytes (p+8) 4+4*Relr.Elf.number t.bytes p 4+4*(g.rows.count-Relr.Elf.number t.bytes (p+4) 4)).getD 0
  (g.dynamic.offset,16*(t.view.tags.length+1)) :: place 6 (24*g.rows.count) ++ place 5 ((t.tag 10).getD 0) ++ place 0x6ffffff0 (2*g.rows.count) ++
    place 0x6ffffef5 hash ++ place 4 (8+8*g.rows.count) ++ place 0x6ffffffe 32 ++ place 0x6ffffffc 28

def flips (g : Good) (b : ByteArray) (seed count : Nat) : IO UInt32 := do
  let t ← IO.ofExcept (LoadedTables.read b g.segments g.dynamic)
  let zones := zones g t
  let mut (seed,both,neither,stricter,bad) := (seed,0,0,0,0)
  let next := fun (n : Nat) => (n*6364136223846793005+1442695040888963407) % 2^64
  for _ in [:count] do
    seed := next seed
    let (start,size) := zones[seed/2^40 % zones.length]!
    seed := next seed
    let at_ := start+seed/2^20 % max size 1
    let bit := seed/2^10 % 8
    let changed := b.set! at_ (b[at_]! ^^^ (2^bit).toUInt8)
    match ours g changed, theirs g changed with
    | [], [] => neither := neither+1
    | [], xs => bad := bad+1; IO.println s!"missed 0x{String.ofList (Nat.toDigits 16 at_)} bit {bit}: {show_ xs}"
    | _, [] => stricter := stricter+1
    | _, _ => both := both+1
  IO.println s!"flips {both} refused by both, {neither} by none, {stricter} only by the stage, {bad} missed"
  return if bad == 0 then 0 else 1

end SystemLink.Meaning

open SystemLink SystemLink.Meaning SystemLink.Stages LinkReference.Command in
def main (args : List String) : IO UInt32 := do
  try
    let (files,rest) := args.span (· != "--")
    let (random,files) := match files with
      | "--flips" :: seed :: count :: files => (some (seed.toNat!,count.toNat!),files)
      | _ => (none,files)
    let path :: copies := files | throw <| .userError "expected a file"
    let s ← interpret (rest.drop 1)
    let (x,_,notes) ← LinkReference.System.plan s.job.unfolded
    let p := Selection.ofPlan x.plan notes.named
    let (_,_,inputs) ← LinkReference.System.opened s.job
    if let some why := LinkReference.System.beyond inputs p then IO.println s!"outside: {why}"; return 3
    let b ← IO.FS.readBinFile path
    match Compare.run (Compare.unloaded x b) b ⟨s.job.folding,false⟩ with
    | .error e => IO.println s!"unknown {path}: {e.replace "\n" " "}"; return 1
    | .ok a =>
      let places := found a p
      let file ← IO.ofExcept (File.open b places.startup)
      let c : Case := ⟨p,places,file⟩
      let some dynamic := file.view.segments.find? (·.kind == 2) | IO.println s!"without {path}"; return 0
      let (wanted,rows) := c.wanted
      let g : Good := ⟨p,places,file.view.segments,dynamic,wanted,rows⟩
      let mut bad : UInt32 := 0
      let (mine,yours) := (gaps c rows ++ ours g b,theirs g b)
      IO.println s!"{if mine.isEmpty && yours.isEmpty then "says" else "differs"} {path}: {show_ mine} | {show_ yours}"
      if !mine.isEmpty || !yours.isEmpty then bad := 1
      for copy in copies do
        let d ← IO.FS.readBinFile copy
        let (mine,yours) := (ours g d,theirs g d)
        IO.println s!"{if mine.isEmpty then "misses" else "refuses"} {copy}: {show_ mine} | {show_ yours}"
        if mine.isEmpty then bad := 1
      if let some (seed,count) := random then bad := max bad (← flips g b seed count)
      return bad
  catch e =>
    IO.eprintln s!"tables-stage: {e}"
    return 2
