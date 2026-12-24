import LinkStaticRelocations
import ElfFormat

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
  format : Format := {}
  /-- Relocations have no addend of their own. It is in the field instead. -/
  inPlace : Bool := false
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

/-- An addend without room of its own is a signed word in the field. Only
relocations of data have one that this stage needs. -/
def heldAddend (f : Format) (b : ByteArray) (target : Objects.Section) (offset : Nat) : Nat :=
  if target.kind == 8 || offset+4 > target.size then 0 else (f.signed (f.number b (target.start+offset) 4) % 2^64).toNat

def decode (b : ByteArray) : ResultOf Object := do
  let f := Format.of b
  let u := f.number b
  need (b.size ≥ f.header && (List.range 7).all (fun i => bytes b i == ((f.ident[i]?).getD 0).toNat) && u 16 2 == 1 &&
    u 20 4 == 1 && u (f.header-12) 2 == f.header && u (f.header-6) 2 == f.section_) "expected an ELF object"
  let sh := f.sections b
  let count := f.sectionCount b
  need (count > 0 && count < 0x100000000 && sh ≥ f.header && sh+f.section_*count ≤ b.size) "section headers"
  let raw := (Array.range count).map fun i => f.readSection b i (sh+f.section_*i)
  need (raw.all fun s => s.index == 0 || s.kind == 8 || s.kind == 0 || s.start+s.size ≤ b.size)
    "section outside file"
  let some names := raw[f.sectionNames b]? | throw "missing section names"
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
    let row := f.symbol
    need (t.stride == row && t.size%row == 0 && strings.start+strings.size ≤ b.size) "bad symbol table"
    for i in [:t.size/row] do
      let (name,info,other,shndx,value,size) := f.readSymbol b (t.start+row*i)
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
      symbols := symbols.push ⟨← cstring b (strings.start+name) (strings.start+strings.size),info,other,sect,value,size⟩
  if symbols.isEmpty then symbols := #[⟨.empty,0,0,0,0,0⟩]
  let mut relocs : Array (Array Reloc) := Array.replicate next #[]
  for s in raw do
    if s.relocations then
      let some (some pos) := position[s.info]? | throw "bad relocation target"
      let some target := raw[s.info]? | throw "bad relocation target"
      need (tables.any (·.index == s.link)) "bad relocation symbol table"
      let mut rows := relocs[pos]!
      if s.kind == 4 then
        let row := f.relocation true
        need (s.stride == row && s.size%row == 0) "bad relocation table"
        for i in [:s.size/row] do
          let p := s.start+row*i
          let (sym,kind) := f.info (f.address b (p+f.word))
          let own := (f.signed (f.address b (p+2*f.word)) % 2^64).toNat
          -- Objects for SH-4 have a part of the addend in the field.
          let more := if u 18 2 == 42 then heldAddend f b target (f.address b p) else 0
          rows := rows.push ⟨f.address b p,kind,sym,(own+more)%2^64⟩
      else if f != {} then
        let row := f.relocation false
        need (s.kind == 9 && s.stride == row && s.size%row == 0) "bad relocation table"
        for i in [:s.size/row] do
          let p := s.start+row*i
          let (sym,kind) := f.info (f.address b (p+f.word))
          rows := rows.push ⟨f.address b p,kind,sym,heldAddend f b target (f.address b p)⟩
      else
        let t ← LinkReference.StaticRelocations.decodeTable b s
        let (held,target) ← if t.hasAddends || t.rows.isEmpty then pure (b,target) else LinkReference.StaticRelocations.opened b target
        for r in t.rows do
          let r ← if t.hasAddends then pure r else do
            pure {r with addend := ← LinkReference.StaticRelocations.implicitWord held target r}
          rows := rows.push ⟨r.offset,r.code,r.symbol,r.addend⟩
      need (rows.all (·.sym < symbols.size)) "relocation symbol out of range"
      relocs := relocs.set! pos rows
  let mut sections := #[]
  for s in raw do
    let some (some pos) := position[s.index]? | continue
    let p := sh+f.section_*s.index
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
        {name, kind := s.kind, flags := s.flags, align := max 1 (f.sectionAlign b p), stride := s.stride,
         size := s.size, data, order, relocs := relocs[pos]!}
  return ⟨u 18 2,f.flags b,u 7 1,sections,symbols,f,f != {} && raw.any (·.kind == 9)⟩

/-! ## Encoding -/

def push (n value : Nat) (b : ByteArray) : ByteArray := Id.run do
  let mut out := b
  let mut v := value
  for _ in [:n] do
    out := out.push v.toUInt8
    v := v/256
  return out

/-- Append a number in the byte order of a format. -/
def pushAs (f : Format) (n value : Nat) (b : ByteArray) : ByteArray := if f.big then b ++ f.encode n value else push n value b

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

def Header.write (h : Header) (b : ByteArray) (f : Format := {}) : ByteArray :=
  let push := pushAs f
  let w := f.word
  b |> push 4 h.name |> push 4 h.kind |> push w h.flags |> push w h.addr |> push w h.start |>
    push w h.size |> push 4 h.link |> push 4 h.info |> push w h.align |> push w h.stride

def ascii (s : String) : Name := s.toUTF8

/-- Section rows and the symbol table, with offsets assigned in file order.
Both the object encoder and the final image use the same ELF records. -/
def symbolRow (name : Nat) (s : Symbol) (sect : Nat) (b : ByteArray) (f : Format := {}) : ByteArray :=
  let push := pushAs f
  let field := if sect ≥ 0x100000000 then sect-0x100000000 else if sect ≥ 0xff00 then 0xffff else sect
  if f.word == 4 then b |> push 4 name |> push 4 s.value |> push 4 s.size |> push 1 s.info |> push 1 s.other |> push 2 field
  else b |> push 4 name |> push 1 s.info |> push 1 s.other |> push 2 field |> push 8 s.value |> push 8 s.size

def indexWord (sect : Nat) := if sect ≥ 0xff00 && sect < 0x100000000 then sect else 0

def write (o : Object) : ByteArray := Id.run do
  let f := o.format
  let push := pushAs f
  let w := f.word
  let row := f.relocation !o.inPlace
  let n := o.sections.size
  let owners := (Array.range n).filter fun i => (o.sections[i]?).any (!·.relocs.isEmpty)
  let relas := renumberOwners n owners
  let symtab := 1+n+owners.size
  let strtab := symtab+1
  let wide : Bool := n ≥ 0xff00
  let names := strtab+1+wide.toNat
  let mut b := ByteArray.mk (Array.replicate f.header 0)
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
    let (t,name) := strings.add (ascii (if o.inPlace then ".rel" else ".rela") ++ s.name)
    strings := t
    b := pad b w
    headers := headers.push ⟨name,if o.inPlace then 9 else 4,if grouped.contains i then 0x240 else 0x40,0,b.size,row*s.relocs.size,symtab,i+1,w,row⟩
    for r in s.relocs do
      b := b |> push w r.offset |> push w (f.joinInfo r.sym r.kind)
      if !o.inPlace then b := push w r.addend b
  let mut symbolNames : Strings := {}
  b := pad b w
  let start := b.size
  let mut locals := 0
  for s in o.symbols do
    let (t,name) := symbolNames.add s.name
    symbolNames := t
    if s.isLocal then locals := locals+1
    b := symbolRow name s s.sect b f
  let (t,name) := strings.add (ascii ".symtab")
  strings := t
  headers := headers.push ⟨name,2,0,0,start,f.symbol*o.symbols.size,strtab,locals,w,f.symbol⟩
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
  b := pad (b ++ strings.data) w
  let shoff := b.size
  let count := headers.size
  headers := headers.modify 0 fun h =>
    {h with size := if count ≥ 0xff00 then count else 0, link := if names ≥ 0xff00 then names else 0}
  for h in headers do b := h.write b f
  let head := (⟨(f.ident ++ [o.ident.toUInt8]).toArray⟩ : ByteArray) |> push 8 0 |> push 2 1 |>
    push 2 o.machine |> push 4 1 |> push w 0 |> push w 0 |> push w shoff |> push 4 o.flags |> push 2 f.header |>
    push 2 0 |> push 2 0 |> push 2 f.section_ |> push 2 (if count ≥ 0xff00 then 0 else count) |>
    push 2 (if names ≥ 0xff00 then 0xffff else names)
  return head.copySlice 0 b 0 f.header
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
