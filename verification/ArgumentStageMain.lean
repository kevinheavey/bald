import LinkReferenceDriver
import ArgumentStage
import LinkReferenceUnfold

/-! Compare what Bald's `show_options` example prints for a command with the options of the Lean linker. The arguments are the output of
the example, the names that it was asked about, separated by commas, and the command. -/
namespace SystemLink.Stages
open Std LinkReference LinkReference.Command

private structure Told where
  settings : Settings := {}
  hidden : List String := []
  versions : List (String × String) := []
  listed : List String := []
  /-- Bald keeps some definitions as assignments of a script, for example if a name has several. The report does not have them. -/
  scripted : Bool := false

private def Told.line (t : Told) (word : String) (rest : List String) : Except String Told := do
  let s := t.settings
  let to := fun (s : Settings) => return {t with settings := s}
  match word, rest with
  | "kind", ["exec"] => to {s with kind := .exec}
  | "kind", ["pie"] => to {s with kind := .pie}
  | "kind", ["shared"] => to {s with kind := .shared}
  | "loader", [x] => to {s with loader := some x}
  | "soname", [x] => to {s with soname := some (CoreLink.named x)}
  | "entry", [x] => to {s with entry := some (CoreLink.named x)}
  | "init", [x] => to {s with init := CoreLink.named x}
  | "fini", [x] => to {s with fini := CoreLink.named x}
  | "undefined", [x] => to {s with undefined := s.undefined ++ [CoreLink.named x]}
  | "required", [x] => to {s with required := s.required ++ [CoreLink.named x]}
  | "path", [x] => to {s with paths := s.paths ++ [x]}
  | "tag", [n,x] => to {s with tags := s.tags ++ [(n.toNat!,x)]}
  | "build-id", [n] => to {s with buildId := some n.toNat!}
  | "page", [n] => to {s with page := n.toNat!}
  | "stack", [n] => to {s with stack := n.toNat!}
  | "flags-1", [n] => to {s with flags1 := n.toNat!}
  | "base", [n] => to {s with base := some n.toNat!}
  | "binding", [x] =>
    let some b := ([("none",.none),("functions",.functions),("all",.all),("non-weak",.nonWeak),("non-weak-functions",.nonWeakFunctions)] :
      List (String × Symbolic)).lookup x | throw s!"unknown binding {x}"
    to {s with binding := b}
  | "value", [name,n] => to {s with values := s.values ++ [(CoreLink.named name,n.toInt!)]}
  | "alias", [name,x] => to {s with aliases := s.aliases ++ [(CoreLink.named name,CoreLink.named x)]}
  | "ignored", [x] => to {s with ignored := s.ignored ++ [CoreLink.named x]}
  | "wraps", [x] => to {s with wraps := s.wraps ++ [x]}
  | "excludes", [x] => to {s with excluded := s.excluded ++ [x]}
  | "order", ["name"] => to {s with order := some .name}
  | "order", ["alignment"] => to {s with order := some .alignment}
  | "hides", [x] => return {t with hidden := x :: t.hidden}
  | "versions", [x,v] => return {t with versions := (x,v) :: t.versions}
  | "script", _ => return {t with scripted := true}
  | "listed", [x] => return {t with listed := x :: t.listed}
  | word, [x] =>
    let b := x == "1"
    match word with
    | "lld" => to {s with lazy := b}
    | "new-tags" => to {s with newTags := b}
    | "now" => to {s with now := b}
    | "relro" => to {s with relro := b}
    | "relr" => to {s with packed := b}
    | "gnu-hash" => to {s with gnuHash := b}
    | "sysv-hash" => to {s with sysvHash := b}
    | "frame-header" => to {s with frameHeader := b}
    | "gc" => to {s with gc := b}
    | "export-all" => to {s with exportDynamic := b}
    | "keep-exported" => to {s with keepExported := b}
    | "export-data" => to {s with exportData := b}
    | "marked" => to {s with marked := b}
    | "strict-versions" => to {s with strictVersions := b}
    | "checks-objects" => to {s with checksObjects := b}
    | "checks-libraries" => to {s with checksLibraries := b}
    | "stack-code" => to {s with stackCode := some b}
    | "origin" => to {s with origin := b}
    | "ibt" => to {s with ibt := b}
    | "shstk" => to {s with shstk := b}
    | "copies" => to {s with copies := b}
    | "weak-null" => to {s with weakNull := b}
    | "retpoline" => to {s with retpoline := b}
    | "multiple" => to {s with multiple := b}
    | "unique" => to {s with unique := b}
    | "lone" => to {s with lone := b}
    | _ => throw s!"unknown word {word}"
  | _, _ => throw s!"bad line {word} {rest}"

def check (args : List String) : IO UInt32 := do
  let path :: names :: command := args | throw (IO.userError "expected a report, names and a command")
  let mut told : Told := {}
  for line in (← IO.FS.readFile path).splitOn "\n" do
    if let word :: rest := line.splitOn "\t" then
      if !line.isEmpty then told ← IO.ofExcept ((told.line word rest).mapError IO.userError)
  let (inv,raw) := LinkReference.Invocation.checker command
  let state ← inv.interpret raw
  let job := state.job.unfolded
  let (_,o,inputs) ← LinkReference.System.opened job
  let own ← match LinkReference.System.informed job o inputs with
    | .ok own => pure own
    | .error e => throw (IO.userError e)
  let t := told
  let s := {t.settings with
    version := fun name => (t.hidden.contains name,t.versions.lookup name), listed := t.listed.contains}
  let bad := (("archive search",s.lazy == own.lazy) :: s.conditions own job.finish).filterMap (fun x => if x.2 || t.scripted && ["values","aliases"].contains x.1 then none else some x.1) ++ (names.splitOn ",").flatMap fun name =>
    (if s.version name == Settings.versionOf own name then [] else [s!"version of {name}"]) ++
      if s.listed name == SystemLink.listed own name then [] else [s!"list with {name}"]
  if bad.isEmpty then
    IO.println (if t.scripted then "agrees: except for its definitions, which it does not show" else "agrees")
    return 0
  IO.println s!"differs: {", ".intercalate bad}"
  return 1

end SystemLink.Stages

def main (args : List String) : IO UInt32 := do
  try SystemLink.Stages.check args
  catch e => IO.eprintln s!"link-reference: {e}"; return 2
