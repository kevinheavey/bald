import WasmLinkValidExplain
import WasmLinkMeaningFind

/-! Check another linker's module against what the claim about whole links asks of it:

    WasmLinkClaimMain a.wasm crt1.o main.o -L lib -lc --export=f

A second line names functions that the stages do not explain (`Explained`) though the search found what they are. -/
namespace WasmLink.Meaning
open CoreLink

/-- The names that would load an archive member if they were looked up now. -/
def loaders (o : Options) (inputs : List Input) : Result (List String) := do
  let (pool, work) ← inputs.foldlM (init := (#[], [])) fun (pool, work) x => do
    let (pool, new) ← shelve pool x
    return (pool, new :: work)
  let (s, _) ← Loading.walk.run {multiple := true} pool (work.reverse.flatten ++ o.undefined.map .need)
  return o.asked.eraseDups.filter fun name => let k := s.names.getD name {}; !k.found && k.member.isSome

def orders : List String → List (List String)
  | [] => [[]]
  | x :: rest => (orders rest).flatMap fun l => (List.range (l.length+1)).map fun i => l.take i ++ [x] ++ l.drop i

/-- What the claim says about a finished file: the first choice of a job for which the file is right, or an error. -/
def explain (j : Job) (path : String) (b : ByteArray) : Result (List Nat) := do
  let s := j.settings
  let first := s.options.asked
  let loaders ← loaders s.options j.inputs
  let more := if loaders.length < 2 then [] else
    ((orders (loaders.take 5)).drop 1).map fun some_ => some_ ++ first.filter (!some_.contains ·)
  let out ← readView path b
  let attempt (asked : List String) : Result (List Nat) := do
    let l ← resolveIn asked s.options j.inputs
    if let some e := l.wrongWidth then throw e
    require l.healthy "an input is not valid"
    for o in l.files do
      for (g, fixups) in o.module.functions.toList.zip o.code.toList do
        require (related o g.body fixups.toList) s!"{o.path}: an index has no relocation"
    let im := l.find out.module
    match Meaning.audit s l im b with
    | .ok () => return l.unexplained im out.module
    -- wasm-ld drops local symbols marked `used`, and Bald keeps them.
    | .error e =>
      let im := l.find out.module (locals := true)
      if (Meaning.audit s l im b).toBool then return l.unexplained im out.module else throw e
  match attempt first with
  | .ok found => return found
  | .error e => match more.findSome? fun asked => (attempt asked).toOption with
    | some found => return found
    | none => throw e

def report (path : String) (args : List String) : IO Unit := do
  let j ← Job.read args
  CoreLink.get (require (!j.settings.relocatable) "relocatable files are not supported")
  let l ← CoreLink.get (resolve j.lax.settings.options j.inputs)
  if let some e := l.beyond then IO.println s!"outside: {e}"; return
  let found ← CoreLink.get (explain j path (← IO.FS.readBinFile path))
  IO.println "right"
  unless found.isEmpty do IO.println s!"{found.length} functions are not explained: {found}"

end WasmLink.Meaning

def main : List String → IO UInt32
  | out :: args => do
    try WasmLink.Meaning.report out args; return 0
    catch e => IO.eprintln s!"{out}: {e}"; return 1
  | [] => do IO.eprintln "usage: WasmLinkClaimMain OUTPUT WASM-LD-ARGUMENTS..."; return 2
