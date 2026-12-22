import PeLinkImageRuntime

/-! Check the runtime tables of PE files, and print what they hold.

    PeLinkRuntimeReplay FILE
    PeLinkRuntimeReplay --damage FILE < PATCHES

Each line of PATCHES has a file position and bytes in hexadecimal. The
second form applies each line alone to the file and prints `ok` or the error.
It clears the checksum first, which would otherwise refuse every change. -/
open CoreLink PeLink

def names (id : ResourceId) : String := match id with
  | .name s => s!"\"{String.ofList (s.map Char.ofNat)}\""
  | .id n => toString n

def show_ (label : String) (xs : Array Nat) : IO Unit :=
  unless xs.isEmpty do IO.println s!"{label} {" ".intercalate (xs.toList.map toString)}"

def report (m : Memory) (r : Runtime) : IO Unit := do
  for f in r.functions do
    IO.println s!"function {f.start} {f.stop} {f.data}"
    match m.frame f with
    | .ok (.x64 (h::_)) =>
      IO.println s!"record {h.version} {h.prologue} {h.frame.1} {h.frame.2/16}"
      for (at_,s) in h.steps do IO.println s!"step {at_} {repr s}"
      match h.tail with
      | .none => pure ()
      | .chain g => IO.println s!"chain {g.start}"
      | .handler _ a _ => IO.println s!"handler {a}"
    | .ok (.arm64 a) =>
      for s in a.prologue do IO.println s!"step {repr s}"
      for (at_,s) in a.epilogues do IO.println s!"epilogue {at_} {s.length}"
      if let some (h,_) := a.handler then IO.println s!"handler {h}"
    | .ok (.packed p) =>
      IO.println s!"packed {if p.fragment then 1 else 0} {p.vectors} {p.registers} {if p.home then 1 else 0} {p.link} {p.frame}"
    | _ => pure ()
  if let some t := r.tls then
    IO.println s!"tls {t.start} {t.stop} {t.index} {t.zeros} {t.align}"
    show_ "callbacks" t.callbacks.toArray
  if let some c := r.config then
    IO.println s!"config {c.size} {c.dependent} {c.cookie.getD 0} {c.flags}"
    show_ "handlers" c.handlers
    show_ "functions" c.functions
    show_ "imports" c.imports
    show_ "jumps" c.jumps
    show_ "continuations" c.continuations
  if let some t := r.resources then
    for (type,l) in t.entries do
      for (name,l) in l.entries do
        for (language,x) in l.entries do
          IO.println s!"resource {names type} {names name} {names language} {x.address} {x.size} {x.codePage}"

def check (b : ByteArray) : Result (Memory × Runtime) := do
  let ⟨(v,r),_⟩ ← examine b
  return (v.memory b,r)

def digit (c : Char) : Nat := if c.isDigit then c.toNat-48 else c.toNat-87

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--damage",path] =>
    let file ← IO.FS.readBinFile path
    let b := (List.range 4).foldl (fun b i => b.set! (PeLink.optional b+64+i) 0) file
    let input ← (← IO.getStdin).readToEnd
    for line in input.splitOn "\n" do
      let [at_,hex] := line.splitOn " " | continue
      let some p := at_.toNat? | throw (.userError s!"bad patch {line}")
      let mut c := b
      let mut ds := hex.toList
      let mut i := p
      while ds.length ≥ 2 do
        let [x,y] := ds.take 2 | break
        c := c.set! i (UInt8.ofNat (16*digit x+digit y))
        ds := ds.drop 2
        i := i+1
      match check c with
      | .ok _ => IO.println "ok"
      | .error e => IO.println s!"error {e}"
    return 0
  | [path] =>
    match check (← IO.FS.readBinFile path) with
    | .ok (m,r) => report m r; return 0
    | .error e => IO.eprintln s!"{path}: {e}"; return 1
  | _ => IO.eprintln "usage: PeLinkRuntimeReplay [--damage] FILE"; return 2
