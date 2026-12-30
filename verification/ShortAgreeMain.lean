import ShortAgree
import ShortCheckDynamic
import ShortRequestAgree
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
  return (([("a loader",c.loaded),("missing names",!c.options.tolerant && c.options.ignored.isEmpty),("optional names",c.separated x t)] ++ Agree.parts x r c first.files t.rows ++ Agree.dynamicSettings r c ++ [("versions of libraries",Agree.sameVersions x c)]).filter (!·.2)).map (·.1)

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
