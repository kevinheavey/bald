import EmptyPatterns

namespace EmptyPatterns.Cases
open LinkReference SystemLink.Stages

private def disk : CoreLink.Files where
  read path := if path == "opts" then some "--export-dynamic-symbol=api".toUTF8 else none

-- Inspect successful parses on both sides. An unknown option cannot pass a
-- negative control merely by making the parser fail.
private def checkJob (args : List String) (expected : Bool) : Bool :=
  match (Invocation.interpret .gnu args : CoreLink.Snapshot _).run disk with
  | .error _ => false
  | .ok s => absent s.job == expected

#guard checkJob ["-static","a.o","b.o"] true
#guard checkJob ["--export-dynamic","a.o"] true
#guard checkJob ["--export-dynamic-symbol=api","a.o"] false
#guard checkJob ["@opts","a.o"] false
#guard checkJob ["--dynamic-list","names","a.o"] false
#guard checkJob ["--export-dynamic-symbol-list=names","a.o"] false
#guard checkJob ["--version-script=versions","a.o"] false
#guard checkJob ["--default-symver","a.o"] false
#guard checkJob ["--version-exports-section=V","a.o"] false

private def listed (name : String) : SystemLink.Options :=
  {patterns := [.literal (SystemLink.letters (SystemLink.splitVersion name).1)]}

#guard SystemLink.listed (listed "api") "api@@V"
#guard !SystemLink.listed (listed "api") "other"

private def hidden : SystemLink.Options :=
  {versions := {active := true, rules := [⟨[],true,.literal (SystemLink.letters "api")⟩]}}

example : ({} : Settings).Patterns {} := matches_all ⟨rfl,rfl⟩ (fun _ => rfl) (fun _ => rfl)

example (name : String) : ¬ ({} : Settings).Patterns (listed name) := by
  intro h
  have bad := h.listed name
  change false = ((SystemLink.letters (SystemLink.splitVersion name).1 ==
    SystemLink.letters (SystemLink.splitVersion name).1) || false) at bad
  simp at bad

example : ¬ ({} : Settings).Patterns hidden := by
  intro h
  have bad := congrArg Prod.fst (h.versions "api")
  exact Bool.false_ne_true bad

end EmptyPatterns.Cases
