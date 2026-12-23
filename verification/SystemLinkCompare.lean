import SystemLinkAudit
import LinkReferenceCfa

/-! Compare an x86-64 file that another linker made with the plan of our own link
of the same inputs. Placement, the PLT and the GOT can differ, and so can the
way a function is bound. Input sections must have the same contents, and each
reference must reach the same symbol.

The file has no map, so sections are found by following it: from exports, the
entry point and the initializers to whatever their references name. -/
namespace SystemLink.Compare
open Std Relr Relr.Elf

/-- After loading, the word holds what the loader finds for this name, plus
the addend. The name includes the library and version that define it. -/
def Bound (x : Image) (v : View) (b : ByteArray) (k : Key) (addend : Int) (site : Nat) : Prop :=
  ∃ e ∈ v.word b site, ∃ row ∈ (match e with | .found row a => if a = (addend % 2^64).toNat then some row else none | _ => none),
    ∃ s ∈ v.symbol b row, s.name = (x.wantedSymbol k).name ∧ s.version = (x.wantedSymbol k).version

instance (x v b k addend site) : Decidable (Bound x v b k addend site) := by
  unfold Bound; infer_instance

/-- A reference of the inputs that goes through a word of the other file. -/
structure Reference (x : Image) (v : View) (b : ByteArray) where
  /-- The field that refers to the symbol, in the other file. -/
  field : Nat
  key : Key
  addend : Int
  site : Nat
  bound : Bound x v b key addend site

/-- Bytes near a relocation of a section that may differ from the input. -/
structure Loose (d : Contribution) where
  reloc : Reloc
  listed : reloc ∈ d.relocs
  first : Nat
  count : Nat
  near : first ≤ reloc.offset ∧ reloc.offset ≤ first+4 ∧ count ≤ 24

def Loose.has {d : Contribution} (f : Loose d) (q : Nat) : Bool := f.first ≤ q && q < f.first+f.count

/-- What the loader writes, as addresses and sizes. -/
def writes (v : View) (b : ByteArray) : List (Nat × Nat) := v.entries.map fun e => (e.site,v.written b e)

def Contribution.needs (d : Contribution) : Nat :=
  4 ||| (if d.writes then 2 else 0) ||| (if d.code then 1 else 0)

/-- An input section at an address of the other file. -/
structure Contents (x : Image) (v : View) (b : ByteArray) where
  atom : Nat
  base : Nat
  loose : Array (Loose x.plan.atoms[atom]!.data)
  aligned : base % x.plan.atoms[atom]!.data.align = 0
  /-- The input bytes, except near relocations. -/
  copied : let d := x.plan.atoms[atom]!.data
    if d.size = 0 then True
    else if d.zero then d.tls = true ∨ v.zeros b base d.size = true ∧ v.allows (Contribution.needs d) base d.size = true
    else v.allows (Contribution.needs d) base d.size = true ∧ ∃ p ∈ v.offset b base d.size,
      (List.range d.size).all (fun q => loose.any (·.has q) || bytes b (p+q) == bytes d.data q) = true
  /-- The loader only writes whole fields of the section. -/
  kept : let d := x.plan.atoms[atom]!.data
    d.size = 0 ∨ (d.zero && d.tls) = true ∨ ∀ w ∈ writes v b, w.1+w.2 ≤ base ∨ base+d.size ≤ w.1 ∨
      loose.any (fun f => base+f.reloc.offset == w.1 && f.reloc.offset+w.2 ≤ f.first+f.count) = true

/-- The bytes of a frame record from `start` in `d`, after its first two words, are
at file position `p`. Linkers may add padding, which means nothing. GNU ld also
removes it. Then both records must have the same instructions, which start at
`first`, as a zero can also be an operand. -/
def SameRecord (b : ByteArray) (d : Contribution) (record : Frames.Record) (loose : Array (Loose d)) (first p : Nat) : Prop :=
  let size := 4+number b p 4
  (List.range (min size record.size-8)).all (fun i => loose.any (·.has (record.start+8+i)) ||
      bytes b (p+8+i) == bytes d.data (record.start+8+i)) = true ∧
    (List.range (size-record.size)).all (fun i => bytes b (p+record.size+i) == 0) = true ∧
    (size < record.size → first ≤ size ∧
      ∃ ops ∈ LinkReference.Frames.Cfa.decode ((List.range (size-first)).map fun i => bytes b (p+first+i)),
        LinkReference.Frames.Cfa.decode ((List.range (record.size-first)).map fun i => bytes d.data (record.start+first+i)) = some ops)

instance (b d record loose first p) : Decidable (SameRecord b d record loose first p) := by
  unfold SameRecord; infer_instance

/-- The whole record at an address, in one segment. -/
def recordAt (v : View) (b : ByteArray) (a : Nat) : Option Nat := do
  v.offset b a (4+number b (← v.offset b a 8) 4)

/-- A frame description of the inputs that an unwinder finds in the other file. -/
structure Frame (x : Image) (v : View) (b : ByteArray) (table : Array Unwind.Row) where
  /-- The input section with the record. -/
  atom : Nat
  record : Frames.Record
  loose : Array (Loose x.plan.atoms[atom]!.data)
  code : Nat
  size : Nat
  at_ : Nat
  sorted : Unwind.sorted table = true
  hit : table.size ≠ 0 ∧ Unwind.lookup table code = (code,at_)
  /-- No other record starts in the function. -/
  alone : ∀ row ∈ table, row.1 ≤ code ∨ code+size ≤ row.1
  /-- Where the instructions start in the record. -/
  first : Nat
  same : ∃ p ∈ recordAt v b at_, SameRecord b x.plan.atoms[atom]!.data record loose first p

structure Report (x : Image) (v : View) (b : ByteArray) (table : Array Unwind.Row) where
  references : Array (Reference x v b) := #[]
  /-- References to code and data of the file itself. -/
  local_ : Nat := 0
  /-- Where each input section lies in the other file. -/
  sections : HashMap Nat Nat := {}
  contents : Array (Contents x v b) := #[]
  frames : Array (Frame x v b table) := #[]
  /-- Thread-local references, which are not followed. -/
  thread : Nat := 0

/-! ## Reading the other file -/

structure Context where
  x : Image
  v : View
  b : ByteArray
  /-- The atom that holds each input section. -/
  atoms : HashMap (Nat × Nat) Nat
  /-- The rows of each name in the dynamic symbol table. -/
  rows : HashMap (List Nat) (List Nat)
  writes : List (Nat × Nat)
  /-- The search table of the unwinder. -/
  table : Array Unwind.Row
  /-- The frame descriptions of each input section, with their own section. -/
  frames : HashMap Nat (List (Nat × Frames.Record))

/-- Nothing can change these bytes, neither the loader nor the program. -/
def Context.fixed (c : Context) (a n flags : Nat) : Bool :=
  c.v.allows flags a n && !(c.v.access.any fun (s,f,_) => s.kind == 1 && f &&& 2 != 0 && s.vaddr < a+n && a < s.vaddr+s.memsz) &&
    c.writes.all fun (p,k) => p+k ≤ a || a+n ≤ p

private def Context.near (c : Context) (a n : Nat) : Option Nat := do
  let p ← c.v.offset c.b a n
  return p

/-- The target of a four-byte displacement at `a` that ends its instruction. -/
private def Context.rip (c : Context) (a : Nat) : Option Nat := do
  let d := number c.b (← c.near a 4) 4
  return (a+4+d+(if d < 2^31 then 0 else 2^64-2^32)) % 2^64

private def Context.starts (c : Context) (a : Nat) (code : List Nat) : Bool :=
  (c.near a code.length).any fun p => (List.range code.length).map (fun i => bytes c.b (p+i)) == code

private def endbr := [0xf3,0x0f,0x1e,0xfa]

private def Context.skip (c : Context) (a : Nat) : Nat := if c.starts a endbr then a+4 else a

/-- The site of an indirect jump, whether or not it has a BND prefix. -/
private def Context.jump (c : Context) (a : Nat) : Option Nat :=
  let a := if c.starts a [0xf2] then a+1 else a
  if c.starts a [0xff,0x25] then c.rip (a+2) else none

/-- The frame program that linkers write for `.plt`. A jump to the loader first
pushes one word, or two in the first entry. The last rule finds out from the
position in an entry whether the word is there. -/
private def pltProgram (ibt : Bool) : List Nat :=
  [0,0x0e,16,0x46,0x0e,24,0x4a,0x0f,11,0x77,8,0x80,0,0x3f,0x1a,if ibt then 0x39 else 0x3b,0x2a,0x33,0x24,0x22]

/-- Version 1, `zR`, factors 1 and -8, return address in column 16, PC-relative
addresses. The caller's frame is above the return address. -/
private def pltHeader : List Nat := [1,0x7a,0x52,0,1,0x78,16,1,0x1b,0x0c,7,8,0x90,1]

/-- If a frame covers a PLT entry, then it describes the entry's code. Returns the
start of the frame. -/
private def Context.covered (c : Context) (a : Nat) (cold : Bool) : Result (Option Nat) := do
  let wrong := "incorrect unwind information for a PLT entry"
  if c.table.isEmpty then return none
  let row := Unwind.lookup c.table a
  let some p := c.v.offset c.b row.2 16 | throw wrong
  let size := number c.b (p+12) 4
  if a < row.1 then return none
  -- The next record, if there is one, starts later than `a`.
  require (c.rip (row.2+8) == some (row.1+4)) wrong
  if row.1+size ≤ a then return none
  let some q := c.v.offset c.b (row.2+4-number c.b (p+4) 4) 24 | throw wrong
  let program := fun p first => (List.range (4+number c.b p 4-first)).map fun i => bytes c.b (p+first+i)
  let trim := fun (l : List Nat) => (l.reverse.dropWhile (· == 0)).reverse
  require (trim (program q 8) == pltHeader && c.fixed row.2 (4+number c.b p 4) 4) wrong
  let own := trim (program p 16)
  if own.isEmpty then require (!cold) wrong
  else
    let last := row.1+size-16
    require (size % 16 == 0 && c.fixed last 16 5 && (c.starts last [0xff,0x25] || c.starts last endbr)) wrong
    require (own == pltProgram (c.starts a endbr) && row.1 % 16 == 0 && (a-row.1)%16 == 0 && row.1 < a) wrong
  return some row.1

/-- An unbound slot leads to code that passes the index of its relocation to
the loader. -/
def Context.lazy (c : Context) (site : Nat) : Bool := (do
  let first := number c.b (← c.near site 8) 8
  let cold := c.skip first
  guard (c.starts cold [0x68])
  let index := number c.b (← c.near (cold+1) 4) 4
  let next := if c.starts (cold+5) [0xf2] then cold+6 else cold+5
  guard (c.starts next [0xe9] && c.fixed cold (next+5-cold) 5)
  let start ← c.rip (next+1)
  guard (c.starts start [0xff,0x35] && c.fixed start 12 5)
  let table ← c.v.tags.lookup 3
  -- The loader fills in the second and third word.
  let words ← c.near table 24
  guard (c.v.segments.any fun s => s.kind == 2 && number c.b words 8 == s.vaddr)
  guard (number c.b (words+8) 16 == 0)
  guard (c.rip (start+2) == some (table+8) && c.jump (start+6) == some (table+16))
  let row := (← c.v.tags.lookup 23)+24*index
  guard (24*index+24 ≤ (← c.v.tags.lookup 2))
  -- The slot leads past the jump of an entry, or to a separate entry.
  let frame ← (c.covered (if first == cold then first-6 else first) true).toOption
  guard (frame.all (· == start))
  return number c.b (← c.near row 8) 8 == site).getD false

/-- The word that a PLT entry jumps through. -/
def Context.entry (c : Context) (a : Nat) : Result Nat := do
  require (c.fixed a 6 5) "unmapped or writable code"
  if features c.x.plan &&& 1 == 1 then require (c.starts a endbr) "missing ENDBR64 on PLT call"
  let some site := c.jump (c.skip a) | throw "invalid PLT entry"
  let _ ← c.covered a false
  if let some e := c.v.sites[site]? then
    if c.v.machine.request e.code == some .jump then
      let flags := (c.v.tags.lookup 30).getD 0 ||| ((c.v.tags.lookup 0x6ffffffb).getD 0 &&& 1)*8
      -- Eager binding never uses the first value.
      require (flags &&& 8 == 8 || c.lazy site) "PLT resolver path differs"
  return site

/-! ## Following references -/

/-- What one reference tells us. -/
inductive Step (c : Context) where
  /-- The start of an input section. -/
  | section_ (atom base : Nat)
  | bound (r : Reference c.x c.v c.b)
  | settled

private def describe (c : Context) (k : Key) : String := s!"`{c.x.plan.label k}'"

private def mergeable (d : Contribution) : Bool := d.flags &&& 0x10 != 0

/-- Linkers join equal strings and constants, so compare the contents. -/
private def Context.same (c : Context) (d : Contribution) (off a : Nat) : Bool := (do
  let step := max d.stride 1
  let first := off/step*step
  let a := a-(off-first)
  let size ← if d.flags &&& 0x20 == 0 then some step else
    ((List.range ((d.size-first)/step)).find? fun i =>
      (List.range step).all fun j => d.data.data[first+i*step+j]? == some 0).map fun n => step*(n+1)
  let p ← c.near a size
  guard (c.fixed a size 4)
  return (c.b.extract p (p+size)).data == (d.data.extract first (first+size)).data).getD false

/-- The function that the loader calls to fill in this word. -/
private def Context.resolver (c : Context) (site : Nat) : Option Nat := do
  let e ← c.v.sites[site]?
  if c.v.machine.request e.code == some .indirect then some e.addend else none

/-- An indirect function of this file is known by the PLT entry that calls it. -/
private def Context.indirect (c : Context) (k : Key) : Bool := c.x.plan.kind k == 10 && !c.x.plan.dynamic k

/-- `a` is where a direct reference to the symbol leads, less the addend. -/
def Context.direct (c : Context) (k : Key) (a : Nat) (addend : Int) : Result (Step c) := do
  let p := c.x.plan
  let differs := s!"reference to {describe c k} differs"
  let published := fun (_ : Unit) => (c.rows.getD (c.x.wantedSymbol k).name []).any fun i =>
    (c.v.symbol c.b i).any fun s => s.value == a && a != 0
  match p.place k with
  | .inside f n off =>
    require (!p.dynamic k) s!"{describe c k} is bound to this file"
    let some i := c.atoms[(f,n)]? | throw s!"{describe c k} is in a discarded section"
    let d := p.atoms[i]!.data
    if mergeable d then
      -- An operand before the end of its instruction has a negative rest.
      let addend := max 0 addend
      let at_ := (off+addend).toNat
      require (at_ < d.size && c.same d at_ (((a : Int)+addend) % 2^64).toNat) differs
      return .settled
    let a ← if !c.indirect k then pure a else do
      let some start := c.resolver (← c.entry a) | throw differs
      pure start
    require (off ≤ a) differs
    return .section_ i (a-off)
  | .shared .. => require (published ()) differs; return .settled
  | .absolute n => require (a == n) differs; return .settled
  | .missing => return .settled
  | .layout _ =>
    match p.label k with
    | "_GLOBAL_OFFSET_TABLE_" => require (c.v.tags.lookup 3 == some a) differs
    | "_DYNAMIC" => require (c.v.segments.any fun s => s.kind == 2 && s.vaddr == a) differs
    | _ => pure ()
    return .settled

/-- The word at `site` holds the address of the symbol after loading. -/
def Context.word (c : Context) (field site : Nat) (k : Key) (addend : Int) : Result (Step c) := do
  if h : Bound c.x c.v c.b k addend site then return .bound ⟨field,k,addend,site,h⟩
  let less := fun (n : Nat) => (((n : Int)-addend) % 2^64).toNat
  if c.indirect k && addend == 0 then
    if let some start := c.resolver site then
      let .inside f n off := c.x.plan.place k | throw s!"reference to {describe c k} differs"
      let some i := c.atoms[(f,n)]? | throw s!"{describe c k} is in a discarded section"
      require (off ≤ start) s!"reference to {describe c k} differs"
      return .section_ i (start-off)
  match c.v.word c.b site with
  | some (.moved n) => c.direct k (less n) addend
  | some (.fixed n) =>
    match c.x.plan.place k with
    | .missing => require (less n == 0) s!"reference to {describe c k} differs"; return .settled
    | .absolute _ => c.direct k (less n) addend
    | _ =>
      require (c.v.kind == 2) s!"missing relocation for {describe c k}"
      c.direct k (less n) addend
  | _ => throw s!"GOT or PLT reference to {describe c k} differs"

/-- A branch goes to the function itself or to a PLT entry. -/
def Context.branch (c : Context) (field a : Nat) (k : Key) : Result (Step c) := do
  match c.x.plan.place k with
  | .inside .. => if !c.x.plan.dynamic k then return ← c.direct k a 0
  | .missing => if !c.x.plan.dynamic k then return .settled
  | .absolute _ | .layout _ => return ← c.direct k a 0
  | .shared .. => pure ()
  c.word field (← c.entry a) k 0

private def displacement (b : ByteArray) (p width : Nat) : Int :=
  let n := number b p width
  if n < 2^(8*width-1) then n else (n : Int)-2^(8*width)

/-- The bytes of a section that a relocation at address `a` may change, as an
offset and size, and what the field refers to. -/
def Context.field (c : Context) (a file : Nat) (d : Contribution) (r : Reloc) (rule : Rule) :
    Result ((Nat × Nat) × Option (Step c)) := do
  let k := c.x.plan.link.key file r.symbol
  -- The call that belongs to a thread-local access can be rewritten with it.
  if c.x.plan.label k == "__tls_get_addr" then return ((r.offset,rule.width),none)
  let own := (r.offset,rule.width)
  let some p := c.near a rule.width | throw "relocated field is not in the file"
  let relative := fun (_ : Unit) => (((a : Int)+displacement c.b p rule.width-r.addend) % 2^64).toNat
  match rule.value with
  | .address =>
    if rule.width == 8 then return (own,some (← c.word a a k r.addend))
    let n := if rule.fit == .signed then displacement c.b p rule.width else (number c.b p rule.width : Int)
    return (own,some (← c.direct k ((n-r.addend) % 2^64).toNat r.addend))
  | .relative =>
    let s := relative ()
    -- Assemblers also use this form for calls.
    let call := r.offset != 0 && d.flags &&& 4 != 0 && [0xe8,0xe9].contains (bytes d.data (r.offset-1)) && r.addend == -4
    if call then return (own,some (← c.branch a s k))
    -- The field ends an instruction that addresses the symbol plus this much.
    return (own,some (← c.direct k s (r.addend+4)))
  | .branch => return (own,some (← c.branch a (relative ()) k))
  | .slotRelative .address =>
    let old := fun i => bytes d.data (r.offset-i)
    let new := fun i => bytes c.b (p-i)
    if r.offset ≥ 2 && [41,42].contains r.code && r.addend == -4 then
      if old 2 == 0x8b && new 2 == 0x8d then
        return ((r.offset-2,6),some (← c.direct k (relative ()) 0))
      -- `mov $f, %reg` moves the top bit of the register number.
      if old 2 == 0x8b && new 2 == 0xc7 then
        return ((r.offset-min r.offset 3,7),some (← c.direct k (displacement c.b p 4 % 2^64).toNat 0))
      if old 2 == 0xff && old 1 == 0x15 && new 2 == 0x67 && new 1 == 0xe8 then
        return ((r.offset-2,6),some (← c.branch a (relative ()) k))
      if old 2 == 0xff && old 1 == 0x25 && new 2 == 0xe9 && bytes c.b (p+3) == 0x90 then
        return ((r.offset-2,6),some (← c.branch a (((a : Int)+3+displacement c.b (p-1) 4) % 2^64).toNat k))
    return (own,some (← c.word a (relative ()) k 0))
  | .tableRelative | .size => return (own,some .settled)
  | v =>
    if v.tls then return (own,none)
    throw s!"unsupported relocation type {r.code}"

private def need (p : Prop) [Decidable p] (what : String) : Result (PLift p) := CoreLink.need p what

/-- Compare one input section with the file, and list what it refers to. -/
def Context.atom (c : Context) (i base : Nat) : Result (Array (Step c) × Nat × Contents c.x c.v c.b) := do
  let a := c.x.plan.atoms[i]!
  let named := s!"{(c.x.plan.link.source.files[a.file]!).path}:({a.data.name})"
  label named do
    let mut steps := #[]
    let mut thread := 0
    let mut loose : Array (Loose c.x.plan.atoms[i]!.data) := #[]
    for h : r in c.x.plan.atoms[i]!.data.relocs do
      if c.x.machine.marker r.code then continue
      let some rule := c.x.machine.rule r.code | throw s!"unsupported relocation type {r.code}"
      let ((first,count),step) ← c.field (base+r.offset) a.file a.data r rule
      -- Rewriting a thread-local access changes instructions around it.
      let (first,count) := if step.isNone then (first-min first 4,count+16) else (first,count)
      let near ← need _ "unsupported field"
      loose := loose.push ⟨r,h,first,count,near.down⟩
      match step with
      | some s => steps := steps.push s
      | none => thread := thread+1
    let d := a.data
    let aligned ← need _ "misaligned section"
    -- Decide one after another for a better message.
    if d.size != 0 && !d.zero then
      require ((c.v.offset c.b base d.size).isSome) "section is not in the file"
      require (c.v.allows (Contribution.needs d) base d.size && (d.writes || !d.code || !c.v.allows 2 base d.size))
        "unmapped or writable code"
    let what := if d.code then "changed caller instructions" else if d.zero then "missing zero-filled storage" else "changed contents"
    let copied ← need _ what
    let kept ← need _ "the loader changes other bytes"
    return (steps,thread,⟨i,base,loose,aligned.down,copied.down,kept.down⟩)

/-- Compare a frame record with the one at an address, and follow its
pointers to code, exception tables and personality routines. -/
def Context.record (c : Context) (i : Nat) (record : Frames.Record) (first at_ : Nat) :
    Result (Array (Step c) × (loose : Array (Loose c.x.plan.atoms[i]!.data)) ×'
      PLift (∃ p ∈ recordAt c.v c.b at_, SameRecord c.b c.x.plan.atoms[i]!.data record loose first p)) := do
  let some p := c.near at_ 8 | throw "frame record is not in the file"
  require (c.fixed at_ (4+number c.b p 4) 4) "unmapped or writable frame record"
  let mut steps := #[]
  let mut loose : Array (Loose c.x.plan.atoms[i]!.data) := #[]
  for h : r in c.x.plan.atoms[i]!.data.relocs do
    if r.offset < record.start || record.start+record.size ≤ r.offset then continue
    let some rule := c.x.machine.rule r.code | throw s!"unsupported relocation type {r.code}"
    let ((from_,count),step) ← c.field (at_+(r.offset-record.start)) c.x.plan.atoms[i]!.file c.x.plan.atoms[i]!.data r rule
    let near ← need _ "unsupported field"
    loose := loose.push ⟨r,h,from_,count,near.down⟩
    steps := steps ++ step.toArray
  let same ← need _ "different frame record"
  return (steps,⟨loose,same⟩)

/-- Compare the unwind information of an input section at `base`. -/
def Context.unwind (c : Context) (i base : Nat) : Result (Array (Step c) × Array (Frame c.x c.v c.b c.table)) := do
  let mut steps := #[]
  let mut out := #[]
  for (j,record) in c.frames.getD i [] do
    let a := c.x.plan.atoms[j]!
    let subject ← record.subject
    let .inside _ _ off := c.x.plan.place (c.x.plan.link.key a.file subject.symbol) | throw "frame without a function"
    let some cie := record.cie | continue
    let encoding ← Frames.encoding a.data.data cie
    let size ← Frames.extent a.data.data encoding (record.start+8)
    let first ← Frames.instructions a.data.data cie encoding record.start
    if size == 0 then continue
    let code := (((base+off : Nat) : Int)+subject.addend).toNat
    let (more,frame) ← label s!"unwind information at offset {code-base} of ({c.x.plan.atoms[i]!.data.name})" do
      let sorted ← need _ "unsorted search table"
      let hit : PLift (c.table.size ≠ 0 ∧ Unwind.lookup c.table code = (code,(Unwind.lookup c.table code).2)) ← need _ "missing frame"
      let alone : PLift (∀ row ∈ c.table, row.1 ≤ code ∨ code+size ≤ row.1) ← need _ "another frame starts in the function"
      let at_ := (Unwind.lookup c.table code).2
      let (more,⟨loose,same⟩) ← c.record j record first at_
      -- The header has the rules at the start of the function.
      let some p := c.near at_ 8 | throw "missing frame"
      let some header := (← Frames.records a.data).find? (·.start == cie) | throw "missing CIE"
      let (rest,_) ← c.record j header header.size (at_+4-number c.b (p+4) 4)
      return (more ++ rest,(⟨j,record,loose,code,size,at_,sorted.down,hit.down,alone.down,first,same.down⟩ : Frame c.x c.v c.b c.table))
    steps := steps ++ more
    out := out.push frame
  return (steps,out)

/-- Follow sections until there are no new ones. Each is compared once. -/
private def follow (c : Context) : Nat → List (Nat × Nat) → Report c.x c.v c.b c.table → Result (Report c.x c.v c.b c.table)
  | _, [], r => .ok r
  | 0, _, _ => .error "too many references"
  | fuel+1, (i,base)::rest, r => do
    if let some old := r.sections[i]? then
      require (old == base) s!"two addresses for {(c.x.plan.link.source.files[c.x.plan.atoms[i]!.file]!).path}:({c.x.plan.atoms[i]!.data.name})"
      return ← follow c fuel rest r
    let (steps,thread,contents) ← c.atom i base
    let (more,frames) ← c.unwind i base
    let mut next := rest
    let mut r := {r with sections := r.sections.insert i base, thread := r.thread+thread, contents := r.contents.push contents
                         frames := r.frames ++ frames}
    for s in steps ++ more do
      match s with
      | .section_ j at_ => next := (j,at_)::next; r := {r with local_ := r.local_+1}
      | .bound e => r := {r with references := r.references.push e}
      | .settled => r := {r with local_ := r.local_+1}
    follow c fuel next r

/-- Places that the loader knows without following a reference. -/
private def Context.seeds (c : Context) : Result (List (Nat × Nat)) := do
  let x := c.x
  let mut out := []
  let start := fun (k : Key) (a : Nat) => match x.plan.place k with
    | .inside f n off => (c.atoms[(f,n)]?).bind fun i =>
        if mergeable x.plan.atoms[i]!.data || x.plan.atoms[i]!.data.tls || a < off then none else some (i,a-off)
    | _ => none
  for (k,_) in x.tables.rowOf.toList do
    let want := x.wantedSymbol k
    if !(x.plan.place k matches .inside ..) then continue
    let found := (c.rows.getD want.name []).filterMap fun i => (c.v.symbol c.b i).filter fun s =>
      s.defined && s.tag == want.tag
    let [s] := found | throw s!"missing or ambiguous export {describe c k}"
    out := (start k s.value).toList ++ out
  if x.plan.options.kind != .shared then
    if let some k := x.plan.link.source.index[x.plan.options.entry.getD "_start"]? then
      out := (start k c.v.start).toList ++ out
  for (name,tag,size) in [(".preinit_array",32,33),(".init_array",25,27),(".fini_array",26,28)] do
    if !x.layout.has name then continue
    let some at_ := c.v.tags.lookup tag | throw s!"missing {name}"
    require (c.v.tags.lookup size == some (x.layout.size name)) s!"{name} has a different size"
    let s := x.layout.sections[x.layout.at_[name]!]!
    out := s.pieces.toList.map (fun (i,off) => (i,at_+off)) ++ out
  -- One function made of pieces from several files.
  for (name,tag,symbol) in [(".init",12,x.plan.options.init),(".fini",13,x.plan.options.fini)] do
    let some i := x.layout.at_[name]? | continue
    let some k := x.plan.link.source.index[symbol]? | continue
    let s := x.layout.sections[i]!
    if x.defined k != s.addr then continue
    let some at_ := c.v.tags.lookup tag | throw s!"missing {symbol}"
    out := s.pieces.toList.map (fun (i,off) => (i,at_+off)) ++ out
  return out

/-- The number of dynamic symbols that the loader can find, from the hash
table that it searches. Section headers may be gone. -/
private def count (v : View) (b : ByteArray) : Nat := (do
  let word := fun a => (v.offset b a 4).map fun p => number b p 4
  if let some table := v.tags.lookup 4 then return ← word (table+4)
  let table ← v.tags.lookup 0x6ffffef5
  let buckets ← word table
  let first ← word (table+4)
  let start := table+16+8*(← word (table+8))
  let last ← (List.range buckets).foldlM (fun m i => return max m (← word (start+4*i))) 0
  if last < first then return first
  -- The last chain ends at a word with its low bit set.
  let ends ← (List.range b.size).find? fun i => ((word (start+4*buckets+4*(last-first+i))).getD 1)%2 == 1
  return last+ends+1).getD 0

/-- The processor features that the file promises to support. The loader
finds the note through both headers. -/
private def promised (v : View) (b : ByteArray) : Result Nat := do
  let [(s,_,align)] := v.access.filter (·.1.kind == 0x6474e553) | do
    require (!v.access.any (·.1.kind == 0x6474e553)) "several GNU property headers"
    return 0
  let bad := "invalid GNU properties"
  require (align == 8 && v.access.any fun (n,_,a) => n.kind == 4 && a == 8 && n.vaddr == s.vaddr && n.filesz == s.filesz) bad
  let some p := v.offset b s.vaddr s.filesz | throw bad
  require (s.filesz ≥ 16 && number b p 4 == 4 && number b (p+4) 4 == s.filesz-16 && number b (p+8) 8 == 0x00554e4700000005) bad
  let rec walk : Nat → Nat → Result Nat
    | 0, _ => throw bad
    | fuel+1, q => do
      if q == s.filesz then return 0
      require (q+8 ≤ s.filesz) bad
      let size := number b (p+q+4) 4
      let next := q+8+(size+7)/8*8
      require (next ≤ s.filesz && (List.range (next-q-8-size)).all fun i => bytes b (p+q+8+size+i) == 0) bad
      if number b (p+q) 4 == 0xc0000002 then
        require (size == 4) bad
        return number b (p+q+8) 4
      walk fuel next
  walk (s.filesz+1) 16

/-- What the loader is asked to do with the file as a whole. -/
private def Context.whole (c : Context) : Result Unit := do
  let own := c.x.dynamic
  let names := fun (ts : List (Nat × Nat)) (tag : Nat) => (ts.filter (·.1 == tag)).map (·.2)
  let theirs := fun tag => (names c.v.tags tag).map (c.v.string c.b)
  let o := c.x.plan.options
  require (c.v.kind == if o.kind == .exec then 2 else 3) "different kind of file"
  require (c.v.interp == o.interp.map fun s => (s.toUTF8.push 0).toList.map UInt8.toNat) "different interpreter"
  require (theirs 1 == c.x.plan.link.source.libraries.toList.map fun l => some (letters l.soname)) "different libraries"
  require (theirs 14 == o.soname.toList.map fun s => some (letters s)) "different name of the library"
  let path := fun new => if o.runpaths.isEmpty || o.newTags != new then [] else [some (letters (":".intercalate o.runpaths))]
  require (theirs 15 == path false && theirs 29 == path true) "dynamic search paths differ"
  let symbolic := fun (ts : List (Nat × Nat)) => (ts.lookup 16).isSome || (ts.lookup 30).getD 0 &&& 2 == 2
  require (symbolic own == symbolic c.v.tags) "symbolic binding differs"
  require ((← promised c.v c.b) == features c.x.plan) "different GNU properties"

/-- The memory of all compared sections, in order. -/
def Report.spans {table : Array Unwind.Row} (r : Report x v b table) : List (Nat × Nat) :=
  let own := r.contents.toList.filterMap fun s =>
    let d := x.plan.atoms[s.atom]!.data
    if d.size == 0 || d.zero && d.tls then none else some (s.base,d.size)
  own.mergeSort fun s t => s.1 ≤ t.1

structure Agreement (x : Image) (b : ByteArray) where
  view : View
  read : View.read b x.machine none = .ok view
  table : Array Unwind.Row
  report : Report x view b table
  /-- A private section is known only by its references. If they led into
  another section, the two would overlap. -/
  apart : CoreLink.Layout.separate 0 report.spans = true

def run (x : Image) (b : ByteArray) : Result (Agreement x b) := do
  require (x.machine == .x86 && !x.plan.options.alone) "comparisons need an x86-64 file with a dynamic loader"
  match seen : View.read b x.machine none with
  | .error e => throw e
  | .ok v =>
    let atoms := x.plan.atoms.zipIdx.foldl (fun m (a,i) => m.insert (a.file,a.data.index) i) {}
    let rows := (List.range (count v b)).foldl (init := {}) fun (m : HashMap (List Nat) (List Nat)) i =>
      match v.symbol b i with
      | some s => m.insert s.name (i::m.getD s.name [])
      | none => m
    let mut frames : HashMap Nat (List (Nat × Frames.Record)) := {}
    let made := x.layout.has ".eh_frame_hdr"
    if made then
      for i in [:x.plan.atoms.size] do
        let a := x.plan.atoms[i]!
        if !Frames.named a.data then continue
        for r in ← Frames.records a.data do
          if r.cie.isNone then continue
          let .inside f n _ := x.plan.place (x.plan.link.key a.file (← r.subject).symbol) | continue
          let some j := atoms[(f,n)]? | continue
          frames := frames.insert j ((i,r)::frames.getD j [])
    let table := ((v.unwind b).map (·.2)).getD #[]
    let c : Context := ⟨x,v,b,atoms,rows,writes v b,table,frames⟩
    let sorted := c.writes.toArray.qsort fun a b => a.1 < b.1
    require ((List.range (sorted.size-1)).all fun i => sorted[i]!.1+sorted[i]!.2 ≤ sorted[i+1]!.1) "overlapping relocations"
    c.whole
    let seeds ← c.seeds
    -- Each frame record can name its header once more.
    let relocs := x.plan.atoms.foldl (fun n a => n+a.data.relocs.size*(if Frames.named a.data then a.data.size else 1)) 0
    let fuel := 1+seeds.length+x.plan.atoms.size+relocs
    let r : Report x v b table ← follow c fuel seeds {}
    require (!r.sections.isEmpty) "nothing to start from"
    let apart ← need (CoreLink.Layout.separate 0 (Report.spans r) = true) "sections overlap"
    return ⟨v,seen,_,r,apart.down⟩

/-- Whatever the loader chooses, a reference followed in the other file has
the same value as a word of ours that stands for the same symbol. The two loaders
only have to find one definition for one name, library and version. -/
theorem same_value {x : Image} {own b : ByteArray} {w v : View} (facts : Facts x own w) (r : Reference x v b)
    {site : Nat} (ours : x.denotes (w.word own site) r.key r.addend) (dynamic : x.plan.dynamic r.key = true)
    (loaded : x.symbol r.key = 0) (c d : View.Choice)
    (agree : ∀ i j s t, w.symbol own i = some s → v.symbol b j = some t → s.name = t.name →
      s.version = t.version → c.find i = d.find j) :
    ∃ g e, w.word own site = some g ∧ v.word b r.site = some e ∧ g.eval c = e.eval d := by
  obtain ⟨e,he,row,hrow,s,hs,name,version⟩ := r.bound
  rcases ours with ⟨word,known⟩ | ⟨nonzero,_⟩
  · obtain ⟨i,hi⟩ := Option.isSome_iff_exists.mp (known dynamic)
    have mine := facts.symbols (r.key,i) (HashMap.mem_toList_iff_getElem?_eq_some.mpr hi)
    refine ⟨_,e,word,he,?_⟩
    have shape : e = .found row (r.addend % 2^64).toNat := by
      cases e <;> simp_all
    subst shape
    have := agree i row _ s mine hs name.symm version.symm
    simp only [Image.target,dynamic,ite_true,hi,Option.getD_some,View.Word.eval,this]
  · exact absurd loaded nonzero

/-- The GOT entry of the symbol is such a word. -/
theorem slot_denotes {x : Image} {own : ByteArray} {w : View} (facts : Facts x own w) {k : Key} {n : Nat}
    (slot : (.address,k,n) ∈ x.plan.slots.toList) : x.denotes (w.word own (x.word n)) k 0 :=
  facts.slots _ slot rfl

/-- So is a pointer in the inputs. -/
theorem pointer_denotes {x : Image} {own : ByteArray} {w : View} (facts : Facts x own w) {f : Image.Field}
    (field : f ∈ x.fields.toList) (value : f.rule.value = .address) (width : f.rule.width = 8) (present : ¬x.absent f) :
    x.denotes (w.word own f.addr) (x.fieldKey f) f.reloc.addend :=
  (facts.words f field value width).resolve_right fun h => present h.1

theorem sections_apart {x : Image} {b : ByteArray} (a : Agreement x b) :
    a.report.spans.Pairwise fun s t => s.1+s.2 ≤ t.1 := (CoreLink.Layout.separate_apart a.apart).2

/-- Memory after the loader, which keeps the bytes of the file except where a
relocation writes. Calls bind functions by writing the same places again. -/
def Loads (v : View) (b : ByteArray) (bias : Nat) (memory : Nat → Nat) : Prop :=
  ∀ a n p q, v.offset b a n = some p → q < n → (∀ w ∈ writes v b, a+q < w.1 ∨ w.1+w.2 ≤ a+q) →
    memory (bias+a+q) = bytes b (p+q)

/-- A compared section has its input bytes in memory, except near
relocations, whichever functions have been bound. -/
theorem loaded_byte {x : Image} {b : ByteArray} {v : View} (s : Contents x v b) {bias : Nat} {memory : Nat → Nat}
    (loads : Loads v b bias memory) (solid : x.plan.atoms[s.atom]!.data.zero = false) {q : Nat}
    (inside : q < x.plan.atoms[s.atom]!.data.size) (away : s.loose.any (·.has q) = false) :
    memory (bias+s.base+q) = bytes x.plan.atoms[s.atom]!.data.data q := by
  have copied := s.copied
  have kept := s.kept
  have some_ : x.plan.atoms[s.atom]!.data.size ≠ 0 := by omega
  simp only [some_,solid,ite_false,Bool.false_eq_true] at copied
  obtain ⟨_,p,hp,same⟩ := copied
  have at_ := List.all_eq_true.mp same q (List.mem_range.mpr inside)
  rw [away,Bool.false_or,beq_iff_eq] at at_
  rw [loads s.base _ p q hp inside ?_,at_]
  intro w hw
  rcases kept with h | h | h
  · exact absurd h some_
  · simp [solid] at h
  · rcases h w hw with h | h | h
    · exact .inr (by omega)
    · exact .inl (by omega)
    · obtain ⟨f,hf,ok⟩ := Array.any_eq_true'.mp h
      have out := Array.any_eq_false'.mp away f hf
      have near := f.near
      simp only [Loose.has,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok out
      omega

/-- An unwinder stopped anywhere in the function finds this record. -/
theorem frame_found {x : Image} {b : ByteArray} {v : View} {table : Array Unwind.Row} (f : Frame x v b table)
    {pc : Nat} (low : f.code ≤ pc) (high : pc < f.code+f.size) : Unwind.lookup table pc = (f.code,f.at_) := by
  have first : (Unwind.lookup table f.code).1 = f.code := by rw [f.hit.2]
  rw [← f.hit.2]
  exact Unwind.lookup_spec f.sorted f.hit.1 first low fun row mem => by
    rcases f.alone row mem with h | h
    · exact .inl h
    · exact .inr (by omega)

/-- Input sections that no reference led to, apart from unwind records and
merged constants. -/
def Report.missed {table : Array Unwind.Row} (r : Report x v b table) : List Atom :=
  (x.plan.atoms.toList.zipIdx.filter fun (a,i) => a.data.size != 0 && !r.sections.contains i &&
    !Frames.named a.data && !mergeable a.data && a.data.kind != 7).map (·.1)

end SystemLink.Compare
