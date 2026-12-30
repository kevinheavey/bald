import ShortAgree
import ShortCheck
import LinkReferenceCommand
import LinkReferenceSystem

/-! `ShortAgreeMain ld.bfd WORD...` tests that the Lean linker and the short rules read a linker's command alike. The answer is `alike`, `otherwise` with exit
status 1, or `outside` if `Short.Agree.asked_correct` is not about such a command. -/
open Short LinkReference LinkReference.Command

def main (words : List String) : IO UInt32 := do
  try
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
