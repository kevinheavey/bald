import MachoLinkReloc
import MachoLinkReadObject

/-! Apply an object's relocations by the rules of `MachoLinkReloc`, for
comparison with a linked image. The input says where a linker put things:

    arch x64|arm64|arm64e
    slides 0|1
    symbol INDEX image|constant|outside VALUE COALESCED DESCRIPTOR STUB SLOT THREAD
    start SECTION ADDRESS                      sections count from zero
    piece SECTION FROM TO OUTPUT               a range of input addresses
    template FIRST LAST
    section SECTION DESCRIPTORS TABLE DATA     both in hexadecimal

STUB, SLOT and THREAD may be `-`. Each `section` line prints the bytes to
store, the pointers for dyld and the fixups that are refused. The object
reader joins paired records too, and must agree. -/
open CoreLink MachoLink MachoLink.Reloc

structure Job where
  arch : Arch := .x64
  slides : Bool := true
  symbols : Array (Option Resolved) := #[]
  starts : Array Int := #[]
  pieces : Array (Nat × Int × Int × Int) := #[]
  template : Option (Int × Int) := none

def Job.context (j : Job) : Context where
  arch := j.arch
  slides := j.slides
  symbol i := (j.symbols[i]?).join
  start i := j.starts.getD i 0
  inside i a :=
    -- The end of the last piece belongs to it.
    let own := j.pieces.filter (·.1 == i)
    ((own.find? fun (_,first,last,_) => first ≤ a ∧ a < last).or
      (own.find? fun (_,_,last,_) => a = last)).map fun (_,first,_,out) => out+(a-first)

def need (o : Option α) (what : String) : Result α :=
  match o with
  | some a => .ok a
  | none => .error s!"bad {what}"

def int (s : String) : Result Int := need s.toInt? s!"number {s}"
def nat (s : String) : Result Nat := need s.toNat? s!"number {s}"
def optionalInt (s : String) : Result (Option Int) := if s == "-" then .ok none else some <$> int s

def digit (c : UInt8) : Result UInt8 :=
  if 48 ≤ c ∧ c ≤ 57 then .ok (c-48) else if 97 ≤ c ∧ c ≤ 102 then .ok (c-87)
  else .error "bad hexadecimal digit"

def unhex (s : String) : Result ByteArray := do
  let b := s.toUTF8
  let mut out := ByteArray.empty
  for i in [1:b.size/2] do
    out := out.push (16*(← digit (b.get! (2*i)))+(← digit (b.get! (2*i+1))))
  return out

def hex (b : ByteArray) : String :=
  let d (n : UInt8) : Char := "0123456789abcdef".toList.getD n.toNat '?'
  String.ofList (b.toList.flatMap fun c => [d (c/16),d (c%16)])

def put (b : ByteArray) (p : Patch) : ByteArray :=
  (List.range p.width).foldl (fun b i => b.set! (p.offset+i) (UInt8.ofNat (p.value/256^i))) b

def readerFixups (arch : Arch) (n : Numbering) (table : ByteArray) : Result (Array Fixup) := do
  let raws ← (Array.range (table.size/8)).mapM fun i => Read.readRaw table (8*i)
  Read.foldFixups arch raws fun r =>
    n.target ⟨r.address,r.number,r.pcrel,r.width,r.external,r.code⟩

def section_ (j : Job) (i : Nat) (descriptors : Bool) (table data : ByteArray) : List String :=
  let c := j.context
  let numbers : Numbering := ⟨fun n => if n < j.symbols.size then some n else none,j.starts.size⟩
  let run (f : Fixup) : Result Output := do
    let source := c.start i+f.offset
    let address ← need (c.inside i source) "place of a field"
    -- Only the third word of a descriptor states an offset.
    let template := if descriptors ∧ f.offset % 24 = 16 then j.template else none
    apply c ⟨address,source,template⟩ f data
  let read := readerFixups j.arch numbers table
  match fixups j.arch numbers data.size table with
  | .error e =>
      -- What the reader lets through, `apply` must refuse.
      match read with
      | .ok read => if read.all fun f => (run f).isOk then [s!"missed {i} {e}"] else [s!"refused {i} - {e}"]
      | .error _ => [s!"refused {i} - {e}"]
  | .ok fixups => Id.run do
      if read.toOption != some fixups then return [s!"refused {i} - the reader disagrees"]
      let mut out := data
      let mut lines := []
      for f in fixups do
        match run f with
        | .ok (.store patches) => out := patches.foldl put out
        | .ok (.pointer p) =>
            let to := match p.to with
              | .here a => s!"here {a}"
              | .bound s a => s!"bound {s} {a}"
            let auth := match p.auth with
              | none => ""
              | some a => s!" key {a.key} {a.diversity} {if a.address then 1 else 0}"
            lines := s!"pointer {i} {p.offset} {to}{auth}" :: lines
        | .error e => lines := s!"refused {i} {f.offset} {e}" :: lines
      return s!"bytes {i} 0x{hex out}" :: lines.reverse

def step (j : Job) (line : String) : Result (Job × List String) := do
  match (line.splitOn " ") with
  | ["arch",a] =>
      let arch ← match a with
        | "x64" => pure Arch.x64
        | "arm64" => pure Arch.arm64
        | "arm64e" => pure Arch.arm64e
        | _ => throw s!"bad architecture {a}"
      return ({j with arch},[])
  | ["slides",v] => return ({j with slides := v == "1"},[])
  | ["symbol",index,home,value,coalesced,descriptor,stub,slot,thread] =>
      require ((← nat index) == j.symbols.size) "symbols are out of order"
      let v ← int value
      let home ← match home with
        | "image" => pure (Home.image v)
        | "constant" => pure (Home.constant v)
        | "outside" => pure Home.outside
        | _ => throw s!"bad home {home}"
      let r : Resolved := ⟨home,coalesced == "1",descriptor == "1",← optionalInt stub,
        ← optionalInt slot,← optionalInt thread⟩
      return ({j with symbols := j.symbols.push (some r)},[])
  | ["start",i,a] =>
      require ((← nat i) == j.starts.size) "sections are out of order"
      return ({j with starts := j.starts.push (← int a)},[])
  | ["piece",i,first,last,out] =>
      return ({j with pieces := j.pieces.push (← nat i,← int first,← int last,← int out)},[])
  | ["template",first,last] => return ({j with template := some (← int first,← int last)},[])
  | ["section",i,descriptors,table,data] =>
      return (j,section_ j (← nat i) (descriptors == "1") (← unhex table) (← unhex data))
  | _ => throw s!"bad line {line}"

def main (args : List String) : IO UInt32 := do
  let [path] := args | do IO.eprintln "usage: MachoLinkRelocReplay FILE"; return 2
  let mut j : Job := {}
  for line in ← IO.FS.lines path do
    match step j line with
    | .error e => IO.eprintln e; return 2
    | .ok (next,out) =>
        j := next
        for l in out do IO.println l
  return 0
