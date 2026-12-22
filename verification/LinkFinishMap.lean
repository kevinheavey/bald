import LinkFinishSymbols

/-! A link map in the layout of GNU ld: archive members with the reference
that needed each, dropped input sections, then the output sections with
their contributions and global symbols. -/
namespace LinkFinish
open LinkObjects Relr.Elf LinkEdit

private def text (n : Name) : String := (String.fromUTF8? n).getD (toString n.data)

private def hex (width n : Nat) : String :=
  let digits := String.ofList (Nat.toDigits 16 n)
  "0x" ++ String.ofList (List.replicate (width-digits.length) '0') ++ digits

private def column (width : Nat) (s : String) : String :=
  s ++ String.ofList (List.replicate (width-s.length) ' ')

/-- A name that fills its column moves the rest to the next line. -/
private def row (name rest : String) : String :=
  if name.length < 16 then column 16 name ++ rest else name ++ "\n" ++ column 16 "" ++ rest

/-- For each archive member, the first file that refers to a name it defines. -/
def reasons (us : Array Input) : List String := Id.run do
  let mut wanted : Std.HashMap Name (Nat × String) := {}
  for (u,i) in us.toList.zipIdx do
    for s in u.object.symbols do
      if !s.isLocal && !s.defined && s.binding != 2 && !wanted.contains s.name then
        wanted := wanted.insert s.name (i,u.name)
  let mut out := []
  for (u,i) in us.toList.zipIdx do
    if !u.name.endsWith ")" then continue
    let hits := u.object.symbols.toList.filterMap fun s => do
      guard (!s.isLocal && s.defined)
      let (k,name) ← wanted[s.name]?
      guard (k != i)
      return (k,name,s.name)
    let best := hits.foldl (fun a h => match a with | some b => if h.1 < b.1 then some h else a | none => some h) none
    out := s!"{column 29 u.name} {(best.map fun (_,name,sym) => s!"{name} ({text sym})").getD ""}"::out
  return out.reverse

structure Contribution where
  addr : Nat
  size : Nat
  name : Name
  file : String
  symbols : List (Nat × Name)

/-- Positions in thread-local storage become addresses, as elsewhere. -/
def contributions (x : Image) (us : Array Input) : Array Contribution × List (Name × Nat × String) := Id.run do
  let base := x.tlsBase
  let mut out := #[]
  let mut gone := []
  for u in us do
    let mut named : Std.HashMap Nat (List (Nat × Name)) := {}
    for s in u.object.symbols do
      if s.isLocal || s.sect == 0 || s.sect ≥ 0x100000000 then continue
      if let some a := u.place (s.sect-1) s.value then
        named := named.insert (s.sect-1) ((a,s.name)::named.getD (s.sect-1) [])
    for (s,i) in u.object.sections.toList.zipIdx do
      if !s.allocated || s.size == 0 || s.kind == 7 || s.name == ascii ".eh_frame" then continue
      let shift := if s.flags &&& 0x400 != 0 then base else 0
      match u.place i 0 with
      | some a => out := out.push ⟨a+shift,s.size,s.name,u.name,
          (named.getD i []).reverse.map fun (p,n) => (p+shift,n)⟩
      | none => gone := (s.name,s.size,u.name)::gone
  return (out.qsort fun a b => a.addr < b.addr,gone.reverse)

def linkMap (x : Image) (l : Linked) : String := Id.run do
  let mut out := #[]
  let members := reasons l.units
  if !members.isEmpty then
    out := out ++ #["Archive member included to satisfy reference by file (symbol)",""] ++ members ++ #[""]
  let (parts,gone) := contributions x l.units
  if !gone.isEmpty then
    out := out ++ #["Discarded input sections",""]
    for (name,size,file) in gone do out := out.push (row s!" {text name}" s!"{hex 16 0} {hex 0 size} {file}")
    out := out.push ""
  out := out ++ #["Linker script and memory map",""]
  for r in x.rows do
    if r.kind == 0 || [2,3,18].contains r.kind && !r.allocated then continue
    out := out ++ #["",row (text r.name) s!"{hex 16 r.addr} {hex 0 r.size}"]
    if !r.allocated then continue
    for p in parts do
      let inside := r.addr ≤ p.addr && p.addr < r.addr+r.size
      if !inside then continue
      out := out.push (row s!" {text p.name}" s!"{hex 16 p.addr} {hex 0 p.size} {p.file}")
      for (a,n) in p.symbols do out := out.push s!"{column 16 ""}{hex 16 a}                {text n}"
  return String.intercalate "\n" out.toList ++ "\n"

end LinkFinish
