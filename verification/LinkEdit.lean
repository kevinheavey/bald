import LinkStaticRelocations

/-! An editable ELF64 relocatable object. Relocation tables are attached to
their target section, and groups list their members by section. Offsets,
string tables and table indices exist only in the encoded file, so an
edit never has to renumber them. The encoder reopens each file it writes. -/
namespace LinkEdit
open LinkObjects Relr.Elf Relr.Elf.Objects

abbrev Name := ByteArray

structure Reloc where
  offset : Nat
  kind : Nat
  sym : Nat
  addend : Nat
  deriving DecidableEq, Inhabited

structure Section where
  name : Name
  kind : Nat
  flags : Nat
  align : Nat
  stride : Nat
  size : Nat
  /-- Empty for NOBITS and for a group, whose members are listed below. -/
  data : ByteArray := .empty
  /-- Position of the section named by a SHF_LINK_ORDER header. -/
  order : Option Nat := none
  relocs : Array Reloc := #[]
  /-- The first word, the signature symbol and the members of a group.
  The encoder adds the relocation tables of the members. -/
  group : Option (Nat × Nat × Array Nat) := none
  deriving DecidableEq, Inhabited

structure Symbol where
  name : Name
  info : Nat
  other : Nat := 0
  /-- A section position plus one, zero, or 2^32 plus a reserved index. -/
  sect : Nat
  value : Nat := 0
  size : Nat := 0
  deriving DecidableEq, Inhabited

def Symbol.binding (s : Symbol) := s.info / 16
def Symbol.kind (s : Symbol) := s.info % 16
def Symbol.isLocal (s : Symbol) : Bool := s.info < 16
def Symbol.defined (s : Symbol) : Bool := s.sect != 0

structure Object where
  machine : Nat
  flags : Nat
  ident : Nat
  sections : Array Section
  /-- Entry zero is the null symbol. -/
  symbols : Array Symbol
  deriving DecidableEq

def absolute := 0x100000000 + 0xfff1
def common := 0x100000000 + 0xfff2

def Section.allocated (s : Section) := s.flags &&& 2 != 0
def Section.zeroFill (s : Section) := s.kind == 8

/-- Profile hints refer to symbols by table position. They cannot change
the meaning of a link, so the model leaves them out. -/
def hint (kind : Nat) := [0x6fff4c02,0x6fff4c03,0x6fff4c09].contains kind

def cstring (b : ByteArray) (start stop : Nat) : ResultOf Name := do
  need (start < stop && stop ≤ b.size) "string outside its table"
  let mut p := start
  for _ in [start:stop] do
    if b.get! p == 0 then return b.extract start p
    p := p+1
    if p == stop then break
  throw "unterminated string"

private def table (kind : Nat) := [2,3,18].contains kind

def decode (b : ByteArray) : ResultOf Object := do
  let u := number b
  need (b.size ≥ 64 && u 0 4 == 0x464c457f && u 4 1 == 2 && u 5 2 == 0x101 && u 16 2 == 1 &&
    u 20 4 == 1 && u 52 2 == 64 && u 58 2 == 64) "expected a little-endian ELF64 object"
  let sh := u 40 8
  let count := sectionCount b
  need (count > 0 && count < 0x100000000 && sh ≥ 64 && sh+64*count ≤ b.size) "section headers"
  let raw := (Array.range count).map fun i => readSection b 8 i (sh+64*i)
  need (raw.all fun s => s.index == 0 || s.kind == 8 || s.kind == 0 || s.start+s.size ≤ b.size)
    "section outside file"
  let some names := raw[sectionNames b]? | throw "missing section names"
  let tables := raw.filter (·.kind == 2)
  need (tables.size ≤ 1) "multiple symbol tables"
  let extra := raw.find? (·.kind == 18)
  -- Physical section numbers become positions in the edited list.
  let mut position : Array (Option Nat) := Array.replicate count none
  let mut next := 0
  for s in raw do
    if s.index != 0 && !s.relocations && !table s.kind && !hint s.kind then
      position := position.set! s.index (some next)
      next := next+1
  let mut symbols := #[]
  if let some t := tables[0]? then
    let some strings := raw[t.link]? | throw "missing symbol names"
    need (t.stride == 24 && t.size%24 == 0 && strings.start+strings.size ≤ b.size) "bad symbol table"
    for i in [:t.size/24] do
      let p := t.start+24*i
      let shndx := u (p+6) 2
      let sect ← if shndx == 0xffff then do
          let some x := extra | throw "missing extended symbol indices"
          need (4*i+4 ≤ x.size) "truncated extended symbol indices"
          pure (u (x.start+4*i) 4)
        else pure shndx
      let sect ← if shndx != 0xffff && shndx ≥ 0xff00 then pure (0x100000000+shndx)
        else if sect == 0 then pure 0
        else do
          let some pos := position[sect]? | throw "symbol section out of range"
          -- Assemblers can emit section symbols for tables. They name no storage.
          pure ((pos.map (·+1)).getD 0)
      symbols := symbols.push ⟨← cstring b (strings.start+u p 4) (strings.start+strings.size),
        u (p+4) 1,u (p+5) 1,sect,u (p+8) 8,u (p+16) 8⟩
  if symbols.isEmpty then symbols := #[⟨.empty,0,0,0,0,0⟩]
  let mut relocs : Array (Array Reloc) := Array.replicate next #[]
  for s in raw do
    if s.relocations then
      let some (some pos) := position[s.info]? | throw "bad relocation target"
      let some target := raw[s.info]? | throw "bad relocation target"
      need (tables.any (·.index == s.link)) "bad relocation symbol table"
      let mut rows := relocs[pos]!
      if s.kind == 4 then
        need (s.stride == 24 && s.size%24 == 0) "bad relocation table"
        for i in [:s.size/24] do
          let p := s.start+24*i
          rows := rows.push ⟨u p 8,u (p+8) 4,u (p+12) 4,u (p+16) 8⟩
      else
        let t ← LinkReference.StaticRelocations.decodeTable b s
        for r in t.rows do
          let r ← if t.hasAddends then pure r else do
            pure {r with addend := ← LinkReference.StaticRelocations.implicitWord b target r}
          rows := rows.push ⟨r.offset,r.code,r.symbol,r.addend⟩
      need (rows.all (·.sym < symbols.size)) "relocation symbol out of range"
      relocs := relocs.set! pos rows
  let mut sections := #[]
  for s in raw do
    let some (some pos) := position[s.index]? | continue
    let p := sh+64*s.index
    let name ← cstring b (names.start+u p 4) (names.start+names.size)
    let order ← if s.flags &&& 0x80 != 0 && s.link != 0 then do
        let some (some target) := position[s.link]? | throw "bad link-order section"
        pure (some target)
      else pure none
    let data := if s.kind == 8 then .empty else b.extract s.start (s.start+s.size)
    if s.kind == 17 then
      need (s.size%4 == 0 && s.size ≥ 4) "bad section group"
      let mut members := #[]
      for i in [1:s.size/4] do
        let some m := position[u (s.start+4*i) 4]? | throw "bad group member"
        members := members ++ m.toArray
      sections := sections.push
        {name, kind := 17, flags := s.flags, align := 4, stride := 4, size := 0,
         group := some (u s.start 4,s.info,members)}
    else
      need (s.link == 0 || order.isSome) "unsupported section link"
      sections := sections.push
        {name, kind := s.kind, flags := s.flags, align := max 1 (u (p+48) 8), stride := s.stride,
         size := s.size, data, order, relocs := relocs[pos]!}
  return ⟨u 18 2,u 48 4,u 7 1,sections,symbols⟩

/-! ## Encoding -/

def push (n value : Nat) (b : ByteArray) : ByteArray := Id.run do
  let mut out := b
  let mut v := value
  for _ in [:n] do
    out := out.push v.toUInt8
    v := v/256
  return out

def pad (b : ByteArray) (align : Nat) : ByteArray := Id.run do
  let mut out := b
  for _ in [:(align-b.size%align)%align] do out := out.push 0
  return out

/-- One copy of each string, in order of first use. -/
structure Strings where
  data : ByteArray := ByteArray.mk #[0]
  known : Std.HashMap Name Nat := {}

def Strings.add (t : Strings) (n : Name) : Strings × Nat :=
  if n.isEmpty then (t,0) else
  match t.known[n]? with
  | some i => (t,i)
  | none => (⟨(t.data ++ n).push 0,t.known.insert n t.data.size⟩,t.data.size)

/-- Local symbols come first in an ELF table. Keep both parts in order. -/
def Object.symbolOrder (o : Object) : Array Nat :=
  let ids := Array.range o.symbols.size
  let islocal := fun i => (o.symbols[i]?).all Symbol.isLocal
  ids.filter islocal ++ ids.filter (!islocal ·)

def renumber (order : Array Nat) : Array Nat := Id.run do
  let mut out := Array.replicate order.size 0
  for h : i in [:order.size] do out := out.set! order[i] i
  return out

/-- The value read back from the encoded file. -/
def Object.normal (o : Object) : Object :=
  let order := o.symbolOrder
  let new := renumber order
  let at' := fun i => new.getD i 0
  {o with
    symbols := order.map (o.symbols.getD · default)
    sections := o.sections.map fun s => {s with
      relocs := s.relocs.map fun r => {r with sym := at' r.sym}
      group := s.group.map fun (w,sig,ms) => (w,at' sig,ms)}}

structure Header where
  name : Nat
  kind : Nat
  flags : Nat
  addr : Nat := 0
  start : Nat
  size : Nat
  link : Nat := 0
  info : Nat := 0
  align : Nat := 1
  stride : Nat := 0

def Header.write (h : Header) (b : ByteArray) : ByteArray :=
  b |> push 4 h.name |> push 4 h.kind |> push 8 h.flags |> push 8 h.addr |> push 8 h.start |>
    push 8 h.size |> push 4 h.link |> push 4 h.info |> push 8 h.align |> push 8 h.stride

def ascii (s : String) : Name := s.toUTF8

/-- Section rows and the symbol table, with offsets assigned in file order.
Both the object encoder and the final image use the same ELF records. -/
def symbolRow (name : Nat) (s : Symbol) (sect : Nat) (b : ByteArray) : ByteArray :=
  let field := if sect ≥ 0x100000000 then sect-0x100000000 else if sect ≥ 0xff00 then 0xffff else sect
  b |> push 4 name |> push 1 s.info |> push 1 s.other |> push 2 field |> push 8 s.value |> push 8 s.size

def indexWord (sect : Nat) := if sect ≥ 0xff00 && sect < 0x100000000 then sect else 0

def write (o : Object) : ByteArray := Id.run do
  let n := o.sections.size
  let owners := (Array.range n).filter fun i => (o.sections[i]?).any (!·.relocs.isEmpty)
  let relas := renumberOwners n owners
  let symtab := 1+n+owners.size
  let strtab := symtab+1
  let wide : Bool := n ≥ 0xff00
  let names := strtab+1+wide.toNat
  let mut b := ByteArray.mk (Array.replicate 64 0)
  let mut strings : Strings := {}
  let mut headers : Array Header := #[⟨0,0,0,0,0,0,0,0,0,0⟩]
  let grouped := o.sections.foldl (init := (Std.HashSet.emptyWithCapacity : Std.HashSet Nat)) fun acc s =>
    (s.group.elim #[] (·.2.2)).foldl (·.insert ·) acc
  for s in o.sections do
    let (t,name) := strings.add s.name
    strings := t
    if let some (word,sig,members) := s.group then
      b := pad b 4
      let start := b.size
      b := push 4 word b
      for m in members do
        b := push 4 (m+1) b
        if let some r := relas[m]?.join then b := push 4 (1+n+r) b
      headers := headers.push ⟨name,17,s.flags,0,start,b.size-start,symtab,sig,4,4⟩
    else
      b := pad b (max 1 s.align)
      headers := headers.push ⟨name,s.kind,s.flags,0,b.size,s.size,(s.order.map (·+1)).getD 0,0,s.align,s.stride⟩
      b := b ++ s.data
  for i in owners do
    let some s := o.sections[i]? | continue
    let (t,name) := strings.add (ascii ".rela" ++ s.name)
    strings := t
    b := pad b 8
    headers := headers.push ⟨name,4,if grouped.contains i then 0x240 else 0x40,0,b.size,24*s.relocs.size,symtab,i+1,8,24⟩
    for r in s.relocs do
      b := b |> push 8 r.offset |> push 4 r.kind |> push 4 r.sym |> push 8 r.addend
  let mut symbolNames : Strings := {}
  b := pad b 8
  let start := b.size
  let mut locals := 0
  for s in o.symbols do
    let (t,name) := symbolNames.add s.name
    symbolNames := t
    if s.isLocal then locals := locals+1
    b := symbolRow name s s.sect b
  let (t,name) := strings.add (ascii ".symtab")
  strings := t
  headers := headers.push ⟨name,2,0,0,start,24*o.symbols.size,strtab,locals,8,24⟩
  let (t,name) := strings.add (ascii ".strtab")
  strings := t
  headers := headers.push ⟨name,3,0,0,b.size,symbolNames.data.size,0,0,1,0⟩
  b := b ++ symbolNames.data
  if wide then
    b := pad b 4
    let (t,name) := strings.add (ascii ".symtab_shndx")
    strings := t
    headers := headers.push ⟨name,18,0,0,b.size,4*o.symbols.size,symtab,0,4,4⟩
    for s in o.symbols do b := push 4 (indexWord s.sect) b
  let (t,name) := strings.add (ascii ".shstrtab")
  strings := t
  headers := headers.push ⟨name,3,0,0,b.size,strings.data.size,0,0,1,0⟩
  b := pad (b ++ strings.data) 8
  let shoff := b.size
  let count := headers.size
  headers := headers.modify 0 fun h =>
    {h with size := if count ≥ 0xff00 then count else 0, link := if names ≥ 0xff00 then names else 0}
  for h in headers do b := h.write b
  let head := ByteArray.empty |> push 4 0x464c457f |> push 4 (0x010102+o.ident*2^24) |> push 8 0 |> push 2 1 |>
    push 2 o.machine |> push 4 1 |> push 8 0 |> push 8 0 |> push 8 shoff |> push 4 o.flags |> push 2 64 |>
    push 2 0 |> push 2 0 |> push 2 64 |> push 2 (if count ≥ 0xff00 then 0 else count) |>
    push 2 (if names ≥ 0xff00 then 0xffff else names)
  return head.copySlice 0 b 0 64
where
  renumberOwners (n : Nat) (owners : Array Nat) : Array (Option Nat) := Id.run do
    let mut out := Array.replicate n none
    for h : i in [:owners.size] do out := out.set! owners[i] (some i)
    return out

theorem bind_read {α β : Type} {x : ResultOf α} {f : α → ResultOf β} {y : β}
    (ok : (x >>= f) = .ok y) : ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x with
  | error e => cases ok
  | ok a => exact ⟨a,rfl,ok⟩

theorem checked {b : Bool} {reason : String} {u : Unit} (ok : need b reason = .ok u) : b := by
  cases b
  · cases ok
  · rfl

/-- Reopen the written file with the ordinary decoder. A malformed edit,
such as an offset or index that does not fit its field, cannot escape. -/
def encode (o : Object) : ResultOf ByteArray := do
  let n := o.normal
  let b := write n
  let again ← decode b
  need (decide (again = n)) "edited object does not survive encoding"
  return b

/-- An encoded object means exactly the edited one, up to the order that
ELF requires for local symbols. -/
theorem encode_sound {o : Object} {b : ByteArray} (ok : encode o = .ok b) :
    decode b = .ok o.normal := by
  unfold encode at ok
  obtain ⟨again,read,rest⟩ := bind_read ok
  obtain ⟨_,same,done⟩ := bind_read rest
  have eq : again = o.normal := of_decide_eq_true (checked same)
  simp only [pure,Except.pure,Except.ok.injEq] at done
  subst b
  rw [read,eq]

/-- Apply an edit to one object. Leave the file alone when the edit
returns nothing. -/
def edit (f : Object → ResultOf (Option Object)) (b : ByteArray) : ResultOf ByteArray := do
  match ← f (← decode b) with
  | none => return b
  | some o => encode o

end LinkEdit
