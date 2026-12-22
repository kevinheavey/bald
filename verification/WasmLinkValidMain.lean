import WasmLinkTables
import WasmLinkValidProofs

/-! `WasmLinkValidMain FILE...` prints a line for each file: `valid`, or
`invalid` or `unsupported` and the reason. `--batch FILE` does the same for
many modules in one file, each after its size in four bytes. -/
open CoreLink WasmLink

/-- Whether a module has a data count section. `decode` drops that fact. -/
def counted (b : ByteArray) : Result Bool := do
  let parts ← Tables.frames.get (b.extract Tables.header.size b.size)
  return parts.any (·.1 == 12)

/-- A verdict on one file. -/
def checkFile (b : ByteArray) : Result Unit := do
  validate (← Tables.decode b) (← counted b)

/-- An accepted file holds a valid module. -/
theorem checkFile_exact : checkFile b = .ok () ↔
    ∃ m, Tables.decode b = .ok m ∧ ∃ c, counted b = .ok c ∧ Valid m c := by
  simp only [checkFile,bind_ok,validate_exact]

def verdict (b : ByteArray) : String :=
  match checkFile b with
  | .ok () => "valid"
  | .error e =>
    let e := e.replace "\n" " "
    -- The module decoder also uses the word for what no engine accepts.
    if (e.splitOn "unsupported: ").length > 1 then s!"unsupported: {e}" else s!"invalid: {e}"

partial def batch (b : ByteArray) (p : Nat) : IO Unit := do
  if p < b.size then
    let size ← get (field b p 4)
    IO.println (verdict (← get (slice b (p+4) size)))
    batch b (p+4+size)

def main : List String → IO UInt32
  | ["--batch",path] => do
    batch (← IO.FS.readBinFile path) 0
    return 0
  | paths => do
    for path in paths do IO.println (verdict (← IO.FS.readBinFile path))
    return 0
