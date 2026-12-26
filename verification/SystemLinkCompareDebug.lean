import LinkReferenceCommand
import SystemLinkCompareDebugFields
import SystemLinkCompareDebugHeaders
import SystemLinkCompareDebugId
import SystemLinkCompareDebugMap
import SystemLinkCompareDebugOrder
import SystemLinkCompareDebugPartial
import SystemLinkCompareDebugPick
import SystemLinkCompareDebugRelocs
import SystemLinkCompareDebugSplit
import SystemLinkCompareDebugSymbols
import SystemLinkCompareDebugUnits

/-! Check the parts of a finished file that do not run: notes, debug information,
symbols and what tools read next to it. See [how it works](../clanker-docs/link-debug-check.md). -/
namespace SystemLink.Debug
open LinkObjects Relr.Elf LinkEdit LinkFinish
open LinkReference.Command (State)

/-- The options that this checker reads by itself. The rest goes to the linker. -/
structure Request where
  /-- `--linker=NAME` in front of the file. -/
  linker : Linker := .bald
  style : Option Style := none
  /-- LLD 18 writes 8 bytes if the command names no style, and newer ones 20. -/
  vague : Bool := false
  /-- The link map and the separate debug file that the command names. An
  empty name stands for that of the output, with `.dbg`. -/
  map : Option String := none
  debug : Option String := none
  rest : List String := []

/-- The last of several options with one name wins. -/
def Request.read (linker : Linker) (args : List String) : Check Request := do
  let mut r : Request := {linker}
  let mut rest := #[]
  let mut path := false
  for arg in args do
    if path then
      r := {r with map := some arg}
      path := false
      continue
    let plain := if arg.startsWith "--" then (arg.drop 1).toString else arg
    let value := fun (name : String) => if plain.startsWith (name ++ "=") then some (plain.drop (name.length+1)).toString else none
    if plain == "-Map" then path := true
    else if let some file := value "-Map" then r := {r with map := some file}
    else if plain == "-separate-debug-file" then r := {r with debug := some ""}
    else if let some file := value "-separate-debug-file" then r := {r with debug := some file}
    else if plain == "-build-id" then r := {r with style := ← Style.read "sha1", vague := linker == .lld}
    else if let some style := value "-build-id" then r := {r with style := ← Style.read style, vague := false}
    else if !["-M","-print-map","-no-fork","-no-incremental","-incremental"].contains plain then rest := rest.push arg
  if path then unsupported "-Map without a file"
  return {r with rest := rest.toList}

/-- The inputs as our own link of the command uses them. -/
structure Plan where
  state : State
  units : Array LinkFinish.Input
  symbols : Array Symbol
  /-- Whether the program can be anywhere in memory, and what it starts with. -/
  kind : Nat
  entry : List Name

def plan (linker : Linker) (args : List String) : IO (Check Plan) := do
  try
    let state ← LinkReference.Command.interpret args
    -- A map needs the place of every section. The other linker can fold other sections than we do.
    -- Only the writer needs to choose a codec. File.carried expands
    -- each finished section according to its own header.
    let job := {state.job with
      given := state.job.given.filter (· != "--compress-debug-sections=zstd")
      finish := {state.job.finish with map := some "-", emitRelocs := false, icf := none}}
    -- Only the comparison can read a reduced table. Our planning link writes no records.
    let job := if state.job.finish.nameless then
        {job with given := job.given.erase LinkReference.Command.namelessRecords}
      else job
    let p ← job.prepare
    let read : ResultOf (Linked × Array Symbol × Nat × Nat) := do
      let own ← p.image.fresh p.notes.named
      let (l,symbols) ← p.stage.linked (← LinkFinish.Image.read own)
      return (l,symbols,number own 16 2,number own 24 8)
    match read with
    | .error e => return .error (.unsupported s!"our own link fails: {e}")
    | .ok (l,symbols,kind,entry) => 
      match l.units.mapM LinkFinish.Input.expanded with
      | .error e => return .error (.unsupported e)
      -- An entry in an archive is the only name that no input needs.
      | .ok units => return .ok ⟨state,← linker.order units [ascii "_start"],symbols,kind,
        (symbols.toList.filter fun s => s.sect != 0 && !s.isLocal && s.value == entry && entry != 0).map (·.name)⟩
  catch e => return .error (.unsupported (toString e))

/-- The objects that `-r` combines, or none if the command writes a program. -/
def partialInputs (linker : Linker) (args : List String) : IO (Check (Option (State × Array String × Array Object))) := do
  try
    -- GNU ld and LLD choose other archive members.
    let state ← LinkReference.Command.interpret (match linker with
      | .gnu => "--flavor=ld.bfd"::args
      | .lld => "--flavor=ld.lld"::args
      | .bald => args)
    let job := state.job
    if !job.finish.relocatable then return .ok none
    if job.given.contains "--compress-debug-sections=zstd" then return .error (.unsupported "--compress-debug-sections with -r")
    let start := if job.explicitEntry then some job.options.start else none
    let (files,name,_) ← job.members (some (Pick.pick (job.options.flavor == some .lld) start))
    match files.mapM fun b => (LinkEdit.decode b).mapError fun e => s!"{name b}: {e}" with
    | .error e => return .error (.unsupported e)
    | .ok os => return .ok (some (state,(files.map name).toArray,os.toArray))
  catch e => return .error (.unsupported (toString e))

/-- What was checked. -/
structure Report (c : Context) where
  sheet : Sheet c
  placed : Placed c
  compared : Compared
  symbols : Nat
  notes : Nat
  /-- The records of `--emit-relocs`, if there are any. -/
  retained : Option Matched

def Report.dwarf {c : Context} (r : Report c) : Dwarf :=
  Dwarf.of ((r.sheet.own.outputs.toList.zip r.sheet.data.toList).map fun (o,d) => (o.name,d)) ""

def check (linker : Linker) (f : File) (p : Plan) : Check (Σ c : Context, Report c) := do
  let o := p.state.job.finish
  must (number f.bytes 18 2 == 62) "file" "expected x86-64"
  let symbols ← f.symbols
  let like := linker == .lld || p.state.job.options.flavor == some .lld
  if o.nameless then
    if like then unsupported "--emit-relocs with --strip-all in LLD mode"
    if symbols.isEmpty then unsupported "--emit-relocs without a symbol table"
  let c := Context.make f p.units symbols linker o.icf.isSome
  -- Bald as LLD puts archive members in an order of its own.
  let c := if linker == .bald && p.state.job.options.flavor == some .lld then Context.make f (c.sorted c.named) symbols linker c.folds else c
  let sheet ← Sheet.make c (o.strip != .nothing) (← f.carried)
  let evidence ← c.described sheet c.named
  let placed ← c.place (if o.nameless then c.wholeSections evidence else evidence)
  if o.nameless then c.independent placed.at_
  let compared ← c.fields sheet placed.at_
  let symbols ← c.table placed.at_ p.symbols
    ⟨o.strip == .all,!(o.discard matches .all),o.discard matches .nothing,o.nameless⟩
  let kept ← if o.emitRelocs then some <$> c.retained sheet placed.at_ p.state.job.gc like o.nameless else pure none
  must (kept.isSome || !f.rows.any fun r => r.kind == 4 && !r.allocated) "retained relocations" "none were asked for"
  c.headers placed.at_ o.emitRelocs
  must (f.kind == p.kind) "ELF header" "another type of file"
  must (p.entry.isEmpty || p.entry.any fun n => ((c.owners[n]?).bind fun (i,s) => c.moved placed.at_ i s).all (· == f.entry)) "ELF header" "another entry point"
  c.fieldsOfSymbols
  return ⟨c,sheet,placed,compared,symbols,← c.carries placed.at_,kept⟩

/-- The files with the rest of split units: a name to look for, and its folder. -/
def Dwarf.splits (d : Dwarf) : Check (List (String × String)) := do
  (← d.units false).1.toList.filterMapM fun u => do
    match u.id, u.root.get? [0x76,0x2130] with
    | some _, some n =>
      let folder ← match u.root.get? [0x1b] with | some v => u.text d v | none => pure .empty
      return some (Debug.text (← u.text d n),Debug.text folder)
    | _, _ => return none

end SystemLink.Debug
