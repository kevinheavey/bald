import WasmLinkMeaningCheck
import WasmLinkOptions
import WasmLinkMeaningFind

/-! Check a module that wasm-ld or Bald has linked, given its arguments:

    WasmLinkMeaningReplay a.wasm crt1.o main.o -L lib -lc --export=f

A module that cannot be checked is an error. -/
namespace WasmLink.Meaning
open CoreLink

def verify (path : String) (args : List String) : IO Unit := do
  -- Relocations kept for other tools say nothing of what the module does.
  let s ← CoreLink.get (Settings.parse (args.filter (· ≠ "--emit-relocs")))
  CoreLink.get (require (!s.relocatable && !s.sharedMemory) "relocatable files and shared memory are not supported")
  let s ← s.takeStubs
  let inputs ← s.inputs.mapM s.load
  let link ← CoreLink.get (resolve s.options inputs)
  if let some e := link.wrongWidth then throw (IO.userError e)
  let out ← CoreLink.get (readView path (← IO.FS.readBinFile path))
  let first := link.find out.module
  let image ← match check link out.module first with
    | .ok () => pure first
    | .error e => do
      -- wasm-ld drops local symbols marked `used`, and Bald keeps them.
      let second := link.find out.module (locals := true)
      if (check link out.module second).toBool then pure second else CoreLink.get (.error e)
  let things := image.place.toList.map (·.1)
  let count (test : Thing → Bool) := things.countP test
  IO.println s!"{count fun | .func .. => true | _ => false} functions, {count fun | .data .. => true | _ => false} data, {things.length} things"

end WasmLink.Meaning

def main : List String → IO UInt32
  | out :: args => do
    try WasmLink.Meaning.verify out args; return 0
    catch e => IO.eprintln s!"{out}: {e}"; return 1
  | [] => do IO.eprintln "usage: WasmLinkMeaningReplay OUTPUT WASM-LD-ARGUMENTS..."; return 2
