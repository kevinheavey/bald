import WasmLinkReloc

/-! Compare relocated fields in linked modules with their formulas. Each line
of standard input names a relocation type, what it refers to and the bytes
that a linker wrote. The answer to each line is `same`, `equal` when the
bytes hold the right number in a shorter form, or what is wrong. -/
open CoreLink WasmLink

def kindOf : String → Result (Option SymbolKind)
  | "func" => .ok (some .func)
  | "data" => .ok (some .data)
  | "global" => .ok (some .global)
  | "section" => .ok (some .section_)
  | "tag" => .ok (some .tag)
  | "table" => .ok (some .table)
  | "type" => .ok none
  | s => .error s!"unknown target {s}"

def foundOf : String → Result Found
  | "defined" => .ok .defined
  | "absent" => .ok .absent
  | "dropped" => .ok .dropped
  | s => .error s!"unknown state {s}"

def natural (s : String) : Result Nat :=
  match s.toNat? with
  | some n => .ok n
  | none => .error s!"expected a number, found {s}"

def integer (s : String) : Result Int :=
  match s.toInt? with
  | some n => .ok n
  | none => .error s!"expected a number, found {s}"

/-- Bytes as decimal numbers separated by commas. -/
def bytesOf (s : String) : Result (List UInt8) :=
  (s.splitOn ",").mapM fun part => do
    let n ← natural part
    require (n < 256) s!"not a byte: {n}"
    return UInt8.ofNat n

def request (words : List String) : Result (Request × List UInt8) := do
  let [kind, target, addend, found, custom, flags, index, slot, address, position,
      tableBase, memoryBase, threadBase, place, bytes] := words
    | throw "expected 15 words"
  let has (flag : String) := (flags.splitOn ",").contains flag
  let q : Request := {
    kind := ← natural kind
    target := ← kindOf target
    addend := ← integer addend
    found := ← foundOf found
    custom := if custom == "-" then none else some custom
    memory64 := has "wide"
    threadLocal := has "thread"
    shared := has "shared"
    movable := has "movable"
    meaning := {
      index := ← natural index
      slot := ← natural slot
      address := ← natural address
      position := ← natural position
      tableBase := ← natural tableBase
      memoryBase := ← natural memoryBase
      threadBase := ← natural threadBase
      place := ← natural place } }
  return (q, ← bytesOf bytes)

def answer (line : String) : String :=
  match request (line.splitOn " ") with
  | .error e => s!"malformed: {e}"
  | .ok (q,bytes) =>
    match q.fill with
    | .error e => s!"rejected: {e}"
    | .ok wanted =>
      if bytes = wanted then "same" else if q.check bytes then "equal"
      else s!"different: wanted {wanted}, found {bytes}"

def main : IO Unit := do
  let input ← (← IO.getStdin).readToEnd
  for line in input.splitOn "\n" do
    if line != "" then IO.println (answer line)
