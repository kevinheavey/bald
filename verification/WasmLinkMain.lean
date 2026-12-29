import WasmLinkClaim
import WasmLinkCombineWrite

/-! `WasmLinkMain ARGUMENTS...` links as `wasm-ld` does, with the same
arguments. See clanker-docs/link-wasm.md. -/
open CoreLink WasmLink WasmLink.Meaning

def run (args : List String) : IO Unit := do
  let args ← Command.expand .llvm 16 args
  if args.any (["--version", "-version", "-v", "-V"].contains ·) then
    IO.println "Lean reference linker for WebAssembly (compatible with LLD)"
    if args.length = 1 then return
  let args := args.filter (!["--version", "-version", "-v", "-V"].contains ·)
  let ⟨s, inputs⟩ ← Job.of args
  let (out, warnings) ← CoreLink.get ((if s.relocatable then combine else link) s inputs)
  for w in warnings do IO.eprintln s!"wasm-ld: warning: {w}"
  IO.FS.writeBinFile s.output out
  IO.setAccessRights s.output ⟨⟨true, true, true⟩, ⟨true, false, true⟩, ⟨true, false, true⟩⟩

def main (args : List String) : IO UInt32 := do
  try run args; return 0
  catch e =>
    for line in (toString e).splitOn "\n" do IO.eprintln s!"wasm-ld: error: {line}"
    return 1
