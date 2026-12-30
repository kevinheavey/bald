import ShortAgree
import ShortCheckDynamic
import ShortRequestAgree
import ShortSectionAgree
import ShortCopyAgree
import SystemLinkMeaningFind
import LinkReferenceCommand
import LinkReferenceSystem

/-! `ShortAgreeMain ld.bfd WORD...` tests that the Lean linker and the short rules read a linker's command alike. The answer is `alike`, `otherwise` with exit
status 1, or `outside` if `Short.Agree.asked_correct` is not about such a command.

`ShortAgreeMain --file FILE ld.bfd WORD...` tests what `Short.Loaded.requests_` assumes about the inputs and the command of a file with a loader. The answers are the same, and
`unknown` with exit status 2 if the checker finds no places in the file. -/
open Short LinkReference LinkReference.Command

/-- `lookups` from the tables of the checker, which reads each library once. No theorem says that they are the same. -/
def quick (x : Inputs) (r : Short.Request) : Lookups :=
  let t := Check.names x r
  let rows : Std.HashMap Short.Name (List NameRow) := .ofList (t.libraries.toList.map fun (o,rs) => (o.needed,rs.toList))
  {rows := fun o => rows.getD o.needed []
   supplied := fun n => (t.supplied[n]?).map fun (i,q) => (t.libraries[i]!.1,q)
   own := t.own.globals.contains
   names := r.asked ++ (t.strong.toList.filter (·.2)).map (·.1)}

/-- `Agree.exporting` from the same tables. -/
def fast (x : Inputs) (r : Short.Request) (c : SystemLink.Meaning.Case) : Agree.Exporting :=
  let t := Check.names x r
  let listed := Std.HashSet.ofList (SystemLink.exported c.options c.link)
  let keys : Std.HashMap Nat Nat := (SystemLink.exportable c.options c.link).foldl (fun s k => (c.places.row[k]?).elim s fun j => s.insertIfNew j k) {}
  let winners : Std.HashMap Short.Name (List (Nat × Nat)) := t.own.globals.fold (fun s n (_,p) => s.alter (splitName n).1 fun ps => some (p :: ps.getD [])) {}
  let rows : Std.HashMap Short.Name (List NameRow) := .ofList (t.libraries.toList.map fun (o,rs) => (o.needed,rs.toList))
  {objects := t.own.x
   wins := fun o i => (t.own.globals[t.own.x[o]!.symbols[i]!.name]?).any fun (_,p,j) => o == p && i == j
   offers := t.shown, wanted := t.wanted, required := t.required, visibility := fun n => t.visibilities.getD n 0, mentioned := t.known
   supplied := fun n => (t.supplied[n]?).map fun (i,q) => (t.libraries[i]!.1,q)
   collects := r.collect && !r.shared, listed := listed.contains
   winners := fun n => winners.getD n [], defined := t.own.globals.contains, behind := t.behind, key := (keys[·]?)
   copies := (Short.entries c.bytes).filter (·.kind == 5), rows := fun o => rows.getD o.needed []}

/-- The definitions that only one description exports, or that differ. -/
def unlike (t : Agree.Exporting) (c : SystemLink.Meaning.Case) : List String := (List.range t.objects.size).flatMap fun o =>
  (List.range t.objects[o]!.symbols.size).filterMap fun i =>
    if Agree.exports t c (storageOf c.link t.objects.size) o i then none else some s!"exports of {String.ofList (t.objects[o]!.symbols[i]!.name.map Char.ofNat)}"

/-- The premises that don't hold for this file. -/
def premises (path : String) (words : List String) : IO (List String) := do
  let files ← Check.gather (words.drop 1)
  let some (x,r) := Check.inputs (files[·]?) words Check.opened | throw (IO.userError s!"the short rules don't know {Agree.unknown (files[·]?) words}")
  let b ← IO.FS.readBinFile path
  let (x,r) := (taken (keeping x r) b,seen (keeping x r) r b)
  let j := (← interpret (words.drop 1)).job
  let (_,o,inputs) ← System.opened j
  let own ← IO.ofExcept (System.informed j o inputs)
  let (y,_,notes) ← System.plan j
  let p := SystemLink.Meaning.Selection.ofPlan y.plan notes.named
  let some a := (SystemLink.Compare.run (SystemLink.Compare.unloaded y b) b {}).toOption | throw (IO.userError "no places")
  let w := SystemLink.Meaning.found a p
  let c : SystemLink.Meaning.Case := ⟨p.grown [],w,← IO.ofExcept (SystemLink.Meaning.File.open b w.startup)⟩
  let (first,_) ← IO.ofExcept (SystemLink.resolve own (SystemLink.supplied own inputs))
  let t := quick x r
  let t_ := fast x r c
  let drops := (Check.bind t_.objects).drops
  let exports := unlike t_ c ++ (List.range c.places.count).filterMap fun j =>
    if Agree.offered t_ c (storageOf c.link t_.objects.size) j then none else some s!"row of {String.ofList ((Short.nameRow b j).name.map Char.ofNat)}"
  let known := (Check.names x r).strong
  return (([("a loader",c.loaded),("missing names",!c.options.tolerant && c.options.ignored.isEmpty),("optional names",c.separated x t)] ++ Agree.parts x r c first.files t.rows ++ Agree.dynamicSettings r c ++ [("versions of libraries",Agree.sameVersions x c)] ++
    Agree.sources t_.objects c (fun o n => drops[o]!.getD n false) ++ Agree.addresses t_.objects c ++ [("copied variables",Agree.copies t_ c known.contains)]).filter (!·.2)).map (·.1) ++ exports.take 5

def main (words : List String) : IO UInt32 := do
  try
    if let "--file" :: path :: words := words then
      let found ← premises path words
      IO.println (if found.isEmpty then "alike" else s!"otherwise: {", ".intercalate found}")
      return if found.isEmpty then 0 else 1
    let files ← Check.gather (words.drop 1)
    let some c := Short.Command.of (files[·]?) words | IO.println s!"outside: the short rules don't know {Agree.unknown (files[·]?) words}"; return 0
    let j := (← interpret (words.drop 1)).job
    let (_,o,inputs) ← System.opened j
    let own ← IO.ofExcept (System.informed j o inputs)
    let found := Agree.faults c own inputs
    if own.kind == .shared || own.interp.isSome then IO.println s!"outside: no program without a loader{String.join (found.map (", " ++ ·))}"; return 0
    if !Agree.covers c.request own then IO.println s!"outside: {", ".intercalate found}"; return 0
    let p ← System.program j
    if !SystemLink.single own inputs then IO.println "outside: a name with two definitions that are the same number"; return 0
    if Agree.agrees c own inputs p then IO.println "alike"; return 0
    IO.println s!"otherwise: {if found.isEmpty then "the files that the command names" else ", ".intercalate found}"; return 1
  catch e => IO.println s!"unknown: {e}"; return 2
