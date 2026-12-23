import LinkFinishDebug
import LinkFinishOptions

/-! Symbol tables of a finished image, and the two ways to recover where the
linker placed each input section. The static linker already writes local
symbols, so marker symbols in the inputs report their addresses through the
output symbol table. Dynamic jobs record the placement themselves. -/
namespace LinkFinish
open LinkObjects Relr.Elf LinkEdit

/-- Output symbols use final section indices, or 2^32 plus a reserved index. -/
def Image.symbols (x : Image) : ResultOf (Array Symbol) := do
  let some t := x.rows.find? (·.kind == 2) | return #[]
  let some strings := x.rows[t.link]? | throw "missing output symbol names"
  let extra := x.rows.find? (·.kind == 18)
  let b := x.file
  let f := x.format
  let u := f.number b
  let mut out := #[]
  for i in [:t.size/f.symbol] do
    let (name,info,other,raw,value,size) := f.readSymbol b (t.start+f.symbol*i)
    let sect := if raw == 0xffff then (extra.map fun e => u (e.start+4*i) 4).getD 0
      else if raw ≥ 0xff00 then 0x100000000+raw else raw
    out := out.push ⟨← cstring b (strings.start+name) (strings.start+strings.size),info,other,sect,value,size⟩
  return out

/-- Names which the linker makes up for its own use. -/
def internal (n : Name) : Bool := hasPrefix n "\x01icf:"

/-- Visible in one module only. -/
def _root_.LinkEdit.Symbol.hidden (s : Symbol) : Bool := s.other%4 == 1 || s.other%4 == 2

/-- Local symbols come first in an ELF table. -/
def arrange (symbols : Array Symbol) : Array Symbol :=
  symbols.filter Symbol.isLocal ++ symbols.filter (!Symbol.isLocal ·)

/-- The symbol table, its names and any extended indices. `first` is the
section index of the table itself. -/
def symbolTables (first : Nat) (ordered : Array Symbol) (f : Format := {}) : List Extra := Id.run do
  let mut rows := ByteArray.empty
  let mut names : Strings := {}
  let mut wide := false
  for s in ordered do
    let (t,name) := names.add s.name
    names := t
    rows := symbolRow name s s.sect rows f
    if indexWord s.sect != 0 then wide := true
  let locals := (ordered.filter Symbol.isLocal).size
  let base : List Extra := [
    ⟨ascii ".symtab",2,0,f.word,f.symbol,first+1,locals,rows⟩,
    ⟨ascii ".strtab",3,0,1,0,0,0,names.data⟩]
  if wide then
    let words := ordered.foldl (fun b s => pushAs f 4 (indexWord s.sect) b) .empty
    return base ++ [⟨ascii ".symtab_shndx",18,0,4,4,first,0,words⟩]
  return base

/-- The output section that holds an address. The end of a section belongs
to it only when no other section starts there. -/
def Image.sectionAt (x : Image) (tls : Bool) (a : Nat) : Nat :=
  let rows := x.rows.toList.zipIdx.filter fun (r,_) => r.allocated && r.tls == tls
  let hit := (rows.find? fun (r,_) => r.addr ≤ a && a < r.addr+r.size) <|>
    rows.find? fun (r,_) => a == r.addr+r.size
  (hit.map Prod.snd).getD absolute

/-- A label between sections counts for the one before it. It has to move with
the image, unlike an absolute symbol. -/
def Image.labelAt (x : Image) (tls : Bool) (a : Nat) : Nat :=
  let i := x.sectionAt tls a
  if i != absolute || tls then i else
    let before := x.rows.toList.zipIdx.filter fun (r,_) => r.allocated && !r.tls && r.addr+r.size ≤ a
    (before.foldl (init := none) fun best (r,i) => match best with
      | some (stop,_) => if stop ≤ r.addr+r.size then some (r.addr+r.size,i) else best
      | none => some (r.addr+r.size,i)).elim absolute (·.2)

def Image.tlsBase (x : Image) : Nat :=
  (((programs x.file).find? (·.kind == 7)).map (·.vaddr)).getD 0

/-! ## Markers -/

def markerPrefix := "\x01bald:"

def marker (id : Nat) (place : Option (Nat × Nat)) : Name :=
  match place with
  | none => s!"{markerPrefix}{id}".toUTF8
  | some (s,off) => s!"{markerPrefix}{id}:{s}:{off}".toUTF8

def readMarker (n : Name) : Option (Nat × Option (Nat × Nat)) := do
  guard (hasPrefix n markerPrefix)
  let text ← String.fromUTF8? (n.extract markerPrefix.utf8ByteSize n.size)
  match text.splitOn ":" with
  | [id] => return (← id.toNat?,none)
  | [id,s,off] => return (← id.toNat?,some (← s.toNat?,← off.toNat?))
  | _ => none

/-- Merged sections and relaxed code do not move as one block. Mark every
referenced offset in them. -/
def scattered (machine : Nat) (s : LinkEdit.Section) := s.flags &&& 0x10 != 0 || machine != 62

/-- Allocated positions which the metadata stage will need. With `all`,
that includes the start of every section. -/
def wanted (o : Object) (all : Bool) : Array (Nat × Nat) := Id.run do
  let mut seen : Std.HashSet (Nat × Nat) := {}
  let mut out := #[]
  let ordinary := fun (s : LinkEdit.Section) =>
    s.allocated && s.size > 0 && s.kind != 7 && s.name != ascii ".eh_frame"
  if all then
    for (s,i) in o.sections.toList.zipIdx do
      if ordinary s then
        seen := seen.insert (i,0)
        out := out.push (i,0)
  for s in o.sections do
    if !all && !carried false s then continue
    for r in s.relocs do
      let some sym := o.symbols[r.sym]? | continue
      if sym.sect == 0 || sym.sect ≥ 0x100000000 || (!sym.isLocal && !all) then continue
      let some t := o.sections[sym.sect-1]? | continue
      if !ordinary t then continue
      let off := if !scattered o.machine t then 0 else
        if sym.kind == 3 then (sym.value+r.addend)%2^64 else sym.value
      if off > t.size || (off == t.size && t.flags &&& 0x10 != 0) then continue
      if !seen.contains (sym.sect-1,off) then
        seen := seen.insert (sym.sect-1,off)
        out := out.push (sym.sect-1,off)
  return out

/-- Local symbols have no effect on resolution, layout or relocation. The
marker of the object itself goes in front of its other symbols. -/
def mark (id : Nat) (o : Object) (all : Bool) : Object :=
  let rows := (wanted o all).map fun (s,off) =>
    let tls := (o.sections[s]?).any (·.flags &&& 0x400 != 0)
    ({name := marker id (some (s,off)), info := if tls then 6 else 0, sect := s+1, value := off} : Symbol)
  let own : Symbol := {name := marker id none, info := 0, sect := absolute}
  let shift := fun i => if i == 0 then 0 else i+1
  {o with
    symbols := o.symbols.extract 0 1 ++ #[own] ++ o.symbols.extract 1 o.symbols.size ++ rows
    sections := o.sections.map fun s => {s with
      relocs := s.relocs.map fun r => {r with sym := shift r.sym}
      group := s.group.map fun (w,sig,ms) => (w,shift sig,ms)}}

/-- Collect the markers of the objects in the link, in output order. The static
linker leaves out source file names. They go before the locals they own. -/
def recover (x : Image) (inputs : Array (String × Object)) : ResultOf (Linked × Array Symbol) := do
  let rows ← x.symbols
  let mut order := #[]
  let mut found : Std.HashMap (Nat × Nat × Nat) Nat := {}
  let mut symbols := #[]
  let mut named : Std.HashMap Name Nat := {}
  for s in rows do
    match readMarker s.name with
    | some (id,none) =>
      order := order.push id
      if let some (_,o) := inputs[id]? then
        symbols := symbols ++ o.symbols.filter fun s => s.kind == 4 && s.isLocal
    | some (id,some (sect,off)) => found := found.insert (id,sect,off) s.value
    | none =>
      if !internal s.name then symbols := symbols.push s
      if !s.isLocal && s.sect != 0 then named := named.insert s.name s.value
  let units ← order.mapM fun id => do
    let some (name,o) := inputs[id]? | throw "unknown input marker"
    let place := fun s off =>
      found[(id,s,off)]? <|>
        if (o.sections[s]?).all (scattered o.machine) then none else (found[(id,s,0)]?).map (·+off)
    pure (Input.mk name o place)
  return (⟨units,fun n => named[n]?⟩,symbols)

/-! ## Recorded placement -/

/-- One object of a dynamic job, with the physical index and the address of
each live section, and storage for COMMON symbols and copies. -/
structure Record where
  name : String
  file : ByteArray
  sections : List (Nat × Nat)
  /-- The object before any edit of its symbol names. -/
  original : Option Object := none
  /-- Where an offset in a physical section went, if the linker removed
  alignment padding. -/
  moved : Nat → Nat → Nat := fun _ off => off

/-- Physical section numbers of the edited sections. -/
def physical (b : ByteArray) : Array Nat := Id.run do
  let f := Format.of b
  let sh := f.sections b
  let mut out := #[]
  for i in [1:f.sectionCount b] do
    let kind := f.number b (sh+f.section_*i+4) 4
    if ![2,3,4,9,18,Objects.crelKind].contains kind && !hint kind then out := out.push i
  return out

/-- The most constraining visibility of each name, from its references as well. -/
def constrained (os : Array Object) : Std.HashMap Name Nat :=
  os.foldl (init := {}) fun m o => o.symbols.foldl (init := m) fun m s =>
    let v := s.other%4
    if s.isLocal || v == 0 then m else m.insert s.name (min v (m.getD s.name v))

/-- Follow the usual ELF rule: a strong definition wins over a weak one, and
otherwise the first live definition wins. -/
def recorded (x : Image) (records : List Record) (extra imports : List Symbol) (discard : Discard) : ResultOf (Linked × Array Symbol) := do
  let base := x.tlsBase
  let units ← records.toArray.mapM fun r => do
    let o ← decode r.file
    let numbers := physical r.file
    need (numbers.size == o.sections.size) "changed section numbering"
    let live : Std.HashMap Nat Nat := .ofList r.sections
    let place := fun s off => do
      let n ← numbers[s]?
      let a ← live[n]?
      let t ← o.sections[s]?
      let off := r.moved n off
      return if t.flags &&& 0x400 != 0 then a+off-base else a+off
    pure (Input.mk r.name o place,r.original.getD o)
  let mut locals := #[]
  let mut globals : Array Symbol := #[]
  let mut index : Std.HashMap Name Nat := {}
  let output := fun (u : Input) (s : Symbol) => (do
    if s.sect == absolute then return s
    guard (s.sect != 0 && s.sect < 0x100000000)
    let a ← u.place (s.sect-1) s.value
    let tls := s.kind == 6
    let stop ← u.place (s.sect-1) (s.value+s.size)
    return {s with value := a, size := stop-a, sect := x.sectionAt tls (if tls then a+base else a)} : Option Symbol)
  for (u,_) in units do
    for s in u.object.symbols do
      if s.name.isEmpty || s.kind == 3 then continue
      let merged := s.isLocal && s.sect != 0 && (u.object.sections[s.sect-1]?).any (·.flags &&& 0x10 != 0)
      if discard == .merged && merged && hasPrefix s.name ".L" then continue
      let some s := output u s | continue
      if s.isLocal then locals := locals.push s
      else match index[s.name]? with
        | none =>
          index := index.insert s.name globals.size
          globals := globals.push s
        | some i =>
          if (globals[i]?).any (·.binding == 2) && s.binding != 2 then globals := globals.set! i s
  -- Storage without an input section, such as COMMON symbols and copies.
  for s in extra do
    let s := if s.sect == absolute then s else {s with sect := x.labelAt (s.kind == 6) (if s.kind == 6 then s.value+base else s.value)}
    match index[s.name]? with
    | none =>
      index := index.insert s.name globals.size
      globals := globals.push s
    | some _ => pure ()
  let named : Std.HashMap Name Nat := .ofList (globals.toList.map fun s => (s.name,s.value))
  let visibility := constrained (units.map (·.1.object))
  globals := (globals.filter (!internal ·.name)).map fun s =>
    {s with other := s.other-s.other%4+visibility.getD s.name (s.other%4)}
  return (⟨units.map fun (u,o) => {u with object := o},fun n => named[n]?⟩,#[default] ++ locals ++ globals ++ imports)

end LinkFinish
