import SystemLinkWrite
import DynHash

/-! What a finished file has to mean. A `View` holds what the loader
finds in the bytes, starting from the program headers. It never reads the
writer's data structures. `Sound` relates it to the inputs and the plan. -/
namespace SystemLink
open Std Relr Relr.Elf Relr.Mapping

/-- A dynamic relocation with its site, type, symbol row and addend. -/
abbrev Entry := Image.Entry

structure View where
  kind : Nat
  start : Nat
  segments : List Mapping.Segment
  /-- The same headers with permission bits and alignment. -/
  access : List (Mapping.Segment × Nat × Nat)
  tags : Tags
  interp : Option (List Nat)
  /-- RELR sites read their addend from the field. -/
  entries : List Entry
  sites : HashMap Nat Entry
  /-- Library and version names by version index. -/
  versions : List (Nat × List Nat × List Nat)

namespace View

/-- A NUL-terminated string at a file position. -/
def text (b : ByteArray) (p : Nat) : List Nat := Id.run do
  let mut out := []
  for i in [p:b.size] do
    let c := bytes b i
    if c == 0 then break
    out := c :: out
  return out.reverse

private def rela (b : ByteArray) (t : Option Table) : List Entry :=
  match t with
  | none => []
  | some t => (List.range (t.size/24)).map fun i =>
    let p := t.offset+24*i
    ⟨number b p 8,number b (p+8) 4,number b (p+12) 4,number b (p+16) 8⟩

private def needs (b : ByteArray) (ss : List Mapping.Segment) (strings first count : Nat) :
    Result (List (Nat × List Nat × List Nat)) := do
  let at_ := fun (p : Nat) => match mapRange ss b.size p 16 with
    | some n => (.ok n : Result Nat)
    | none => .error "unmapped version requirements"
  let mut out := []
  let mut p := first
  for _ in [:count] do
    let n ← at_ p
    require (number b n 2 == 1) "invalid version requirements"
    let library := text b (strings+number b (n+4) 4)
    let mut q := p+number b (n+8) 4
    for _ in [:number b (n+2) 2] do
      let m ← at_ q
      let name := text b (strings+number b (m+8) 4)
      require (number b m 4 == Dynamic.HashIndex.sysvHash name) "invalid version hash"
      out := (number b (m+6) 2,library,name) :: out
      q := q+number b (m+12) 4
    p := p+number b (n+12) 4
  return out

/-- The dynamic tags up to DT_NULL. DT_NEEDED can repeat. -/
private def directory (b : ByteArray) (s : Mapping.Segment) : Result Tags := do
  let all := (List.range (s.filesz/16)).map fun i => (number b (s.offset+16*i) 8,number b (s.offset+16*i+8) 8)
  let ts := all.takeWhile (·.1 != 0)
  require (ts.length < all.length) "unterminated dynamic section"
  let single := (ts.filter (·.1 != 1)).map (·.1)
  require (single.eraseDups.length == single.length) "repeated dynamic tag"
  return ts

def read (b : ByteArray) : Result View := do
  require (b.size ≥ 64 && number b 0 8 % 2^56 == 0x10102464c457f && number b 18 2 == 62 && number b 54 2 == 56)
    "invalid ELF header"
  let start := number b 32 8
  let count := number b 56 2
  require (start+56*count ≤ b.size) "truncated program headers"
  let access := (List.range count).map fun i =>
    let p := start+56*i
    (⟨number b p 4,number b (p+8) 8,number b (p+16) 8,number b (p+32) 8,number b (p+40) 8⟩,
      number b (p+4) 4,number b (p+48) 8)
  let ss := access.map (·.1)
  require (layoutOk ss b.size) "overlapping load segments"
  let [dyn] := ss.filter (·.kind == 2) | throw "expected one dynamic segment"
  require (mapRange ss b.size dyn.vaddr dyn.filesz == some dyn.offset) "unmapped dynamic segment"
  let ts ← directory b dyn
  let packed ← table b ss ts 36 35 37 8
  let some sites := readIncremental (payload b packed) | throw "invalid packed relocations"
  let mut packedEntries := []
  for p in sites do
    let some off := mapRange ss b.size p 8 | throw "unmapped packed relocation"
    packedEntries := ⟨p,8,0,number b off 8⟩ :: packedEntries
  let main ← table b ss ts 7 8 9 24
  let jumps ← match ts.lookup 23, ts.lookup 2, ts.lookup 20 with
    | none, none, none => pure none
    | some p, some n, some 7 =>
      let some off := mapRange ss b.size p n | throw "unmapped PLT relocations"
      pure (some ⟨p,off,n⟩)
    | _, _, _ => throw "incomplete PLT tags"
  let entries := packedEntries ++ rela b main ++ rela b jumps
  let versions ← match ts.lookup 0x6ffffffe, ts.lookup 0x6fffffff, ts.lookup 5 with
    | none, none, _ => pure []
    | some p, some n, some s =>
      let some strings := mapRange ss b.size s 1 | throw "unmapped dynamic strings"
      needs b ss strings p n
    | _, _, _ => throw "incomplete version tags"
  let interp := (ss.find? (·.kind == 3)).map fun s => (List.range s.filesz).map fun i => bytes b (s.offset+i)
  return {kind := number b 16 2, start := number b 24 8, segments := ss, access, tags := ts, interp, entries
          sites := entries.foldl (fun m e => m.insert e.site e) {}, versions}

variable (v : View) (b : ByteArray)

def offset (a n : Nat) : Option Nat := mapRange v.segments b.size a n

/-- A string that a dynamic tag or symbol names. -/
def string (i : Nat) : Option (List Nat) := do
  let base ← v.offset b (← v.tags.lookup 5) 1
  return text b (base+i)

structure Symbol where
  name : List Nat
  defined : Bool
  value : Nat
  version : Option (List Nat × List Nat)
  deriving DecidableEq, Repr

def symbol (i : Nat) : Option Symbol := do
  let p ← v.offset b ((← v.tags.lookup 6)+24*i) 24
  let name ← v.string b (number b p 4)
  let index ← match v.tags.lookup 0x6ffffff0 with
    | none => pure 0
    | some t => (v.offset b (t+2*i) 2).map fun p => number b p 2
  return ⟨name,number b (p+6) 2 != 0,number b (p+8) 8,v.versions.lookup index⟩

/-- The value which an eight-byte word has once the loader is done,
when that is an address or a constant. -/
inductive Word where
  /-- Stays as stored. -/
  | fixed (value : Nat)
  /-- Follows the load address of this file. -/
  | moved (value : Nat)
  /-- The definition that the loader finds for a symbol row. -/
  | found (row addend : Nat)
  deriving DecidableEq, Repr

/-- The loader's choices: where it puts the file, and the run-time
address of each symbol row. -/
structure Choice where
  bias : Nat
  find : Nat → Nat

def Word.eval (c : Choice) : Word → Nat
  | .fixed n => n % 2^64
  | .moved n => (c.bias+n) % 2^64
  | .found row addend => (c.find row+addend) % 2^64

/-- Apply the psABI formula of the relocation at this address, if any. -/
def word (a : Nat) : Option Word :=
  match v.sites[a]? with
  | none => (v.offset b a 8).map fun p => .fixed (number b p 8)
  | some e =>
    match e.code with
    | 8 => some (.moved e.addend)
    | 1 => some (.found e.row e.addend)
    | 6 | 7 => some (.found e.row 0)
    | _ => none

/-- The span lies in one load segment with these permissions. -/
def allows (flags a n : Nat) : Bool :=
  v.access.any fun (s,f,_) => s.kind == 1 && f &&& flags == flags && s.vaddr ≤ a && a+n ≤ s.vaddr+s.memsz

/-- The loader clears this span, or the file stores zeros there. -/
def zeros (a n : Nat) : Bool :=
  (v.access.any fun (s,_,_) => s.kind == 1 && s.vaddr+s.filesz ≤ a && a+n ≤ s.vaddr+s.memsz) ||
    match v.offset b a n with
    | some p => (b.extract p (p+n)).data.all (· == 0)
    | none => n == 0

/-- The TLS template, as address, stored size, total size and alignment. -/
def template : Option (Nat × Nat × Nat × Nat) :=
  (v.access.find? (·.1.kind == 7)).map fun (s,_,a) => (s.vaddr,s.filesz,s.memsz,a)

end View

/-- Section contents with the relocated fields cleared. -/
def clear (data : ByteArray) (rs : List Reloc) : ByteArray :=
  rs.foldl (fun d r =>
    match rule r.code with
    | some k => (List.range k.width).foldl (fun d i => d.set! (r.offset+i) 0) d
    | none => d) data

/-- Spans in order, without overlap. -/
def separate : Nat → List (Nat × Nat) → Bool
  | _, [] => true
  | low, (a,n)::rest => low ≤ a && separate (a+n) rest

namespace Image
variable (x : Image)

/-- The run-time address of a symbol plus an addend. -/
def target (k : Key) (addend : Int) : View.Word :=
  if x.plan.dynamic k then .found ((x.tables.rowOf[k]?).getD 0) (addend % 2^64).toNat
  else if x.plan.moves k then .moved ((x.symbol k+addend) % 2^64).toNat
  else .fixed ((x.symbol k+addend) % 2^64).toNat

/-- The address of a symbol inside this file. For a loader-bound name
this is a PLT entry or a copy, which the file publishes for everyone. -/
def here (k : Key) (addend : Int) : View.Word :=
  let n := ((x.symbol k+addend) % 2^64).toNat
  if x.plan.options.kind.pic && (x.plan.dynamic k || x.plan.moves k) then .moved n else .fixed n

/-- The word stands for the symbol: the loader's choice, or the
published stand-in for it. -/
def denotes (w : Option View.Word) (k : Key) (addend : Int) : Prop :=
  (w = some (x.target k addend) ∧ (x.plan.dynamic k = true → (x.tables.rowOf[k]?).isSome = true)) ∨ (x.symbol k ≠ 0 ∧ w = some (x.here k addend))

instance (w : Option View.Word) (k : Key) (addend : Int) : Decidable (x.denotes w k addend) := by
  unfold denotes; infer_instance

def fieldKey (f : Field) : Key := x.plan.link.key (x.plan.atoms[f.atom]!).file f.reloc.symbol

/-- The version that a name must have in the output. -/
def wantedVersion (k : Key) : Option (List Nat × List Nat) :=
  match x.plan.place k with
  | .shared l i =>
    let lib := x.plan.link.source.libraries[l]!
    lib.symbols[i]!.version.map fun v => (letters lib.soname,letters v)
  | _ => none

/-- The address that other modules must see. Thread-local symbols have
an offset in the template instead. -/
def published (k : Key) : Nat :=
  if x.plan.kind k == 6 then (match x.plan.place k with
    | .inside .. => x.defined k - x.layout.template
    | _ => 0)
  else if x.symbol k != 0 then x.symbol k else x.defined k

def wantedSymbol (k : Key) : View.Symbol :=
  let regular := match x.plan.place k with
    | .inside .. | .absolute _ => true
    | .shared l i => (x.plan.copyAt.contains (l,x.plan.link.source.libraries[l]!.symbols[i]!.value)) &&
        x.plan.kind k ≤ 1
    | _ => false
  ⟨letters (splitVersion (x.plan.label k)).1,regular,x.published k,x.wantedVersion k⟩

/-- All memory with contents of its own, apart from the headers. -/
def spans : List (Nat × Nat) :=
  let own := x.layout.sections.toList.flatMap fun s =>
    if !s.solid then [] else
    if s.pieces.isEmpty then [(s.addr,s.size)]
    else s.pieces.toList.map fun (a,off) => (s.addr+off,x.plan.atoms[a]!.data.size)
  own.mergeSort fun a b => decide (a.1 < b.1 || (a.1 == b.1 && a.2 ≤ b.2))

end Image

/-- A definition chosen for a name really has that name. -/
def Global.honest (r : Resolved) (g : Global) : Prop :=
  match g.owner with
  | .regular f i => r.files[f]!.symbols[i]!.name = g.name ∧ r.files[f]!.symbols[i]!.location ≠ .undefined
  | .shared l i =>
    let s := r.libraries[l]!.symbols[i]!
    let (base,version) := splitVersion g.name
    s.defined = true ∧ s.name = base ∧ (if version = none then s.hidden = false else s.version = version)
  | _ => True

instance (r : Resolved) (g : Global) : Decidable (g.honest r) := by
  unfold Global.honest
  split <;> infer_instance

/-- Facts about a file and the loader's view of it. -/
structure Facts (x : Image) (b : ByteArray) (v : View) : Prop where
  /-- Fixed programs keep their addresses, and others can move. -/
  kind : v.kind = if x.plan.options.kind = .exec then 2 else 3
  start : v.start = x.entryPoint
  interp : v.interp = x.plan.options.interp.map fun s => (s.toUTF8.push 0).toList.map UInt8.toNat
  /-- Different contents never share memory. -/
  apart : separate 0 x.spans = true
  /-- Input bytes outside relocated fields are copied, and zero-filled
  storage starts out as zero. -/
  copied : ∀ i ∈ List.range x.plan.atoms.size,
    let c := x.plan.atoms[i]!.data
    let a := x.layout.atoms[i]!
    if c.tls && c.zero then ∃ t ∈ v.template, t.1+t.2.1 ≤ a ∧ a+c.size ≤ t.1+t.2.2.1
    else if c.zero || c.size == 0 then v.zeros b a c.size = true
    else ∃ p ∈ v.offset b a c.size,
      (clear (b.extract p (p+c.size)) c.relocs.toList).data = (clear c.data c.relocs.toList).data
  /-- Contents have at least the access and alignment that they ask for. -/
  access : ∀ i ∈ List.range x.plan.atoms.size,
    let c := x.plan.atoms[i]!.data
    let a := x.layout.atoms[i]!
    a % c.align = 0 ∧ (c.tls && c.zero || v.allows (4 + (if c.writes then 2 else 0) + if c.code then 1 else 0) a c.size) = true
  /-- The loader can protect the RELRO range, which ends at a page
  boundary, and no data which stays writable is inside. -/
  relro : ∀ s ∈ v.segments, s.kind = 0x6474e552 → v.allows 2 s.vaddr s.memsz = true ∧
    (s.vaddr+s.memsz) % x.plan.options.pageSize = 0 ∧
    ∀ t ∈ x.layout.sections.toList, t.region = .data → t.addr+t.size ≤ s.vaddr ∨ s.vaddr+s.memsz ≤ t.addr
  /-- Each field holds its ABI value, which fits. -/
  fields : ∀ f ∈ x.fields.toList, f.rule.fit.holds f.rule.width f.value = true ∧
    ∃ p ∈ v.offset b f.addr f.rule.width, number b p f.rule.width = f.rule.word f.value
  /-- The thread pointer lies at the aligned end of the template. -/
  thread : ∀ t ∈ v.template, x.layout.template = t.1 ∧ x.layout.thread = alignUp (t.1+t.2.2.1) t.2.2.2 ∧
    t.1 % t.2.2.2 = 0
  /-- Address words in the inputs mean the same after loading. -/
  words : ∀ f ∈ x.fields.toList, f.rule.value = .address → f.rule.width = 8 →
    x.denotes (v.word b f.addr) (x.fieldKey f) f.reloc.addend
  /-- Shorter address fields only name symbols that cannot move. -/
  narrow : ∀ f ∈ x.fields.toList, f.rule.value = .address → f.rule.width ≠ 8 →
    x.here (x.fieldKey f) 0 = .fixed (x.symbol (x.fieldKey f) % 2^64)
  /-- A distance from the code or the GOT survives loading, as both
  ends move together. A missing weak function has no such address. -/
  near : x.plan.options.kind.pic = true → ∀ f ∈ x.fields.toList,
    f.rule.value ∈ [.relative,.branch,.fromTable,.branchFromTable] →
      let k := x.fieldKey f
      x.plan.place k = .missing ∨ x.plan.moves k = true ∨ x.symbol k ≠ 0 ∧ x.plan.dynamic k = true ∨
        (f.rule.value ∈ [.branch,.branchFromTable] ∧ x.callAt.contains k = true)
  /-- Address entries of the GOT mean the symbol that they stand for. -/
  slots : ∀ s ∈ x.plan.slots.toList, s.1 = .address → x.denotes (v.word b (x.word s.2.2)) s.2.1 0
  /-- The jump slot of a PLT entry receives the function's address,
  never the address of the entry itself. -/
  jumps : ∀ s ∈ x.plan.calls.toList.zipIdx, x.plan.dynamic s.1 = true ∧ (x.tables.rowOf[s.1]?).isSome = true ∧
    v.word b (x.jumpSlot s.2) = some (x.target s.1 0)
  /-- The loader performs exactly the planned relocations, each at its
  own writable place. -/
  planned : ∀ e ∈ (x.entries ++ x.jumps).toList, v.sites[e.site]? = some e
  once : v.entries.length = x.entries.size+x.jumps.size ∧ v.sites.size = v.entries.length
  writable : ∀ e ∈ v.entries, v.allows 2 e.site 8 = true
  /-- Each loader-bound name asks for its own library and version. -/
  symbols : ∀ r ∈ x.tables.rowOf.toList, v.symbol b r.2 = some (x.wantedSymbol r.1)
  owners : ∀ g ∈ x.plan.link.source.globals.toList, g.honest x.plan.link.source
  needed : (v.tags.filter (·.1 == 1)).map (fun t => v.string b t.2) =
    x.plan.link.source.libraries.toList.map fun l => some (letters l.soname)
  /-- Both hash tables find every name at its row. -/
  hashed : Dynamic.checkHashes b v.segments v.tags (x.tables.rows.toList.map fun r => letters r.name)
    ((List.range x.tables.rows.size).filter fun i => x.tables.rows[i]!.defined) = true
  directory : v.tags = x.dynamic.dropLast
  /-- Without a loader, the startup code only has to add the load address
  and call resolvers. It never looks for a symbol or a library. -/
  alone : x.plan.options.alone = true → v.interp = none ∧ (∀ t ∈ v.tags, t.1 ≠ 1) ∧
    ∀ e ∈ v.entries, (e.code = 8 ∨ e.code = 37) ∧ e.row = 0

def Sound (x : Image) (b : ByteArray) : Prop := ∃ v, View.read b = .ok v ∧ Facts x b v

private def need (p : Prop) [Decidable p] (what : String) : Result (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error s!"internal error: the output fails its {what} check"

def Image.audit (x : Image) (b : ByteArray) : Result (PLift (Sound x b)) :=
  match seen : View.read b with
  | .error e => .error s!"internal error: unreadable output: {e}"
  | .ok v => do
    let kind ← need _ "kind"
    let start ← need _ "entry point"
    let interp ← need _ "interpreter"
    let apart ← need _ "overlap"
    let copied ← need _ "contents"
    let access ← need _ "permission"
    let relro ← need _ "RELRO"
    let fields ← need _ "relocation"
    let thread ← need _ "thread pointer"
    let words ← need _ "address"
    let narrow ← need _ "short address"
    let near ← need _ "distance"
    let slots ← need _ "GOT"
    let jumps ← need _ "PLT"
    let planned ← need _ "dynamic relocation"
    let once ← need _ "relocation count"
    let writable ← need _ "relocation site"
    let symbols ← need _ "dynamic symbol"
    let owners ← need _ "definition"
    let needed ← need _ "library list"
    let hashed ← need _ "hash table"
    let directory ← need _ "dynamic section"
    let alone ← need _ "startup relocation"
    return ⟨v,seen,⟨kind.down,start.down,interp.down,apart.down,copied.down,access.down,relro.down,fields.down,thread.down,
      words.down,narrow.down,near.down,slots.down,jumps.down,planned.down,once.down,writable.down,symbols.down,owners.down,
      needed.down,hashed.down,directory.down,alone.down⟩⟩

end SystemLink
