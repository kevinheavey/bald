import LinkReferenceDynamicAudit
import LinkReferenceCommand

/-! The dynamic linker and its checks under their former command line.
Tests use it until they move to LinkReferenceLinker. -/
open LinkReference LinkReference.Command LinkReference.Dynamic

private def synopsis := "usage: LinkReferenceDynamicMain [--flavor ld.bfd|ld.lld] ([--repair PREVIOUS] -o|--check|--compare-ASPECT) FILE [OPTION | INPUT]... [--runtime LIBRARY...] [--against LIBRARY...] " ++
  "| --compare-publication FILE [--max-steps N] ... | --compare-exit FILE STATUS [--max-steps N|--until-exit] ... | --check-resolvers FILE STEPS [--bind-not] [--bind-site SITE]... ..."

/-- These comparisons can fall back to the libraries of the job. The
other independent ones need libraries for the second image. -/
private def selfContained := ["--compare-tls","--compare-startup","--compare-pointers","--compare-unwind",
  "--compare-publication"]
private def independent := selfContained ++ ["--compare-exit","--compare-code","--compare-scope"]
private def modes := independent ++ ["-o","--check","--check-resolvers","--compare-plt","--compare-got",
  "--compare-data"]

private def request (mode : String) (args : List String) :
    Except String (DynamicAudit.Request × List String) := do
  let steps := fun (s : String) => do
    let some n := s.toNat? | throw "expected an instruction limit"
    return n
  match mode,args with
  | "--check-resolvers",args => do
    let (resolvers,rest) ← Resolver.Execution.options args
    return ({mode,resolvers},rest)
  | "--compare-publication","--max-steps"::n::rest => return ({mode,resolvers := {fuel := ← steps n}},rest)
  | "--compare-publication",rest => return ({mode,resolvers := {fuel := 4096}},rest)
  | "--compare-exit",value::rest => do
    let some status := value.toNat? | throw synopsis
    unless status < 256 do throw "exit status must fit in one byte"
    match rest with
    | "--until-exit"::rest => return ({mode,status},rest)
    | "--max-steps"::n::rest => return ({mode,status,limit := some (← steps n)},rest)
    | ["--max-steps"] => throw "missing instruction limit"
    | rest => return ({mode,status,limit := some Compare.Chain.defaultFuel},rest)
  | "--compare-exit",[] => throw synopsis
  | _,rest => return ({mode},rest)

private def separateValue (arg : String) : Bool :=
  match longName arg with
  | some name => (valued name).isSome && !optionalValue.contains name
  | none => arg.length == 2 && (arg.toList[1]?).any fun c => (short.lookup c).isSome

/-- The default symbol version and the runtime libraries once had
spellings that GNU ld uses for something else. Every file after
--runtime is a runtime library. -/
private def modern (runtime : Bool) : List String → List String
  | "--version"::v::rest => "--default-version"::v::modern runtime rest
  | "--runtime"::rest => modern true rest
  | x::v::rest =>
    if separateValue x then x::v::modern runtime rest
    else if runtime && !x.startsWith "-" then "--runtime-library"::x::modern runtime (v::rest)
    else x::modern runtime (v::rest)
  | [x] => if runtime && !x.startsWith "-" then ["--runtime-library",x] else [x]
  | [] => []

def main (args : List String) : IO Unit := do
  let (flavor,args) := match args with
    | "--flavor"::f::tail => (["--flavor",f],tail)
    | _ => ([],args)
  let (prior,args) := match args with
    | "--repair"::previous::xs => (some previous,xs)
    | _ => (none,args)
  let mode::path::rest := args | throw (IO.userError synopsis)
  unless modes.contains mode && (prior.isNone || mode == "-o") do throw (IO.userError synopsis)
  let (r,rest) ← IO.ofExcept (request mode rest)
  let (rest,against) ← match rest.splitOn "--against" with
    | [rest] => do
      if independent.contains mode && !selfContained.contains mode then throw (IO.userError synopsis)
      pure (rest,[])
    | [rest,libs] => do
      unless independent.contains mode && !libs.isEmpty do throw (IO.userError synopsis)
      pure (rest,← libs.mapM fun (lib : String) => return InputFile.mk (← IO.FS.readBinFile lib) (some (ascii lib)))
    | _ => throw (IO.userError synopsis)
  let s ← IO.ofExcept (parse {job.systemDirs := false} (flavor ++ modern false rest) >>= State.finish)
  unless [.pie,.shared].contains s.job.kind do throw (IO.userError synopsis)
  if mode == "-o" then
    let p ← DynamicLink.plan s.job
    writeImage path (← LinkDelta.Dynamic.materialize prior p.target) (s.job.kind == .pie)
  else DynamicAudit.run {r with against} s.job path
