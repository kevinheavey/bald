import SystemLinkWrite
import SystemLinkCompareNear
import SystemLinkHash
import RelrLoaded

/-! What a finished file has to mean. A `View` holds what the loader
finds in the bytes, starting from the program headers. It never reads the
writer's data structures. `Sound` relates it to the inputs and the plan. -/
namespace SystemLink
open Std Relr Relr.Elf Relr.Mapping

/-- A dynamic relocation with its site, type, symbol row and addend. -/
abbrev Entry := Image.Entry

structure View where
  machine : Machine
  kind : Nat
  start : Nat
  segments : List Mapping.Segment
  /-- The same headers with permission bits and alignment. -/
  access : List (Mapping.Segment × Nat × Nat)
  /-- Each segment with its physical address. -/
  physical : List (Mapping.Segment × Nat)
  tags : Tags
  interp : Option (List Nat)
  /-- RELR sites read their addend from the field. -/
  entries : List Entry
  sites : HashMap Nat Entry
  /-- Library and version names by version index. -/
  versions : List (Nat × List Nat × List Nat)
  /-- The indexes of those that the loader only warns about when missing. -/
  optional : List Nat
  /-- The versions that the file defines, by index. -/
  own : List (Nat × List Nat)

namespace View

/-- A NUL-terminated string at a file position. -/
def text (b : ByteArray) (p : Nat) : List Nat := Id.run do
  let mut out := []
  for i in [p:b.size] do
    let c := bytes b i
    if c == 0 then break
    out := c :: out
  return out.reverse

/-- What the place of a relocation holds, on machines where the addend is
there. The loader ignores it for requests that need only a symbol. -/
private def held (m : Machine) (b : ByteArray) (ss : List Mapping.Segment) (site code : Nat) : Nat :=
  let word := fun a => (mapRange ss b.size a m.word).elim 0 (m.format.address b)
  match m.request code with
  | some .slot | some .jump | some .copy | some .module => 0
  | some .descriptor => word (site+m.descriptorAddend)
  | _ => word site

private def rela (m : Machine) (b : ByteArray) (ss : List Mapping.Segment) (t : Option Table) : List Entry :=
  match t with
  | none => []
  | some t => (List.range (t.size/m.relocation)).filterMap fun i =>
    let p := t.offset+m.relocation*i
    let site := m.format.address b p
    let (row,code) := m.format.info (m.format.address b (p+m.word))
    -- Every machine has zero for a relocation that does nothing. GNU ld can leave some.
    if code == 0 then none else some ⟨site,code,row,if m.inPlace then held m b ss site code else m.format.address b (p+2*m.word)⟩

def needs (number : ByteArray → Nat → Nat → Nat) (b : ByteArray) (ss : List Mapping.Segment) (strings first count : Nat) :
    Result (List (Nat × List Nat × List Nat) × List Nat) := do
  let at_ := fun (p : Nat) => match mapRange ss b.size p 16 with
    | some n => (.ok n : Result Nat)
    | none => .error "unmapped version requirements"
  let mut out := []
  let mut weak := []
  let mut p := first
  for i in [:count] do
    let n ← at_ p
    -- The last record ends the list. A larger count would lead to it again and again.
    require (number b n 2 == 1 && (i+1 == count || number b (n+12) 4 != 0)) "invalid version requirements"
    let library := text b (strings+number b (n+4) 4)
    let mut q := p+number b (n+8) 4
    for _ in [:number b (n+2) 2] do
      let m ← at_ q
      let name := text b (strings+number b (m+8) 4)
      require (number b m 4 == Dynamic.HashIndex.sysvHash name) "invalid version hash"
      out := (number b (m+6) 2,library,name) :: out
      if number b (m+4) 2 / 2 % 2 == 1 then weak := number b (m+6) 2 :: weak
      q := q+number b (m+12) 4
    p := p+number b (n+12) 4
  return (out,weak)

/-- The defined versions. The first record names the file. -/
def defs (number : ByteArray → Nat → Nat → Nat) (b : ByteArray) (ss : List Mapping.Segment) (strings first count : Nat) :
    Result (List (Nat × List Nat)) := do
  let mut out := []
  let mut p := first
  for i in [:count] do
    let some n := mapRange ss b.size p 28 | throw "unmapped version definitions"
    let name := text b (strings+number b (n+number b (n+12) 4) 4)
    require (number b n 2 == 1 && number b (n+4) 2 == i+1 && (number b (n+2) 2 % 2 == 1) == (i == 0) &&
      number b (n+8) 4 == Dynamic.HashIndex.sysvHash name) "invalid version definition"
    if i != 0 then out := (i+1,name) :: out
    p := p+number b (n+16) 4
  return out

/-- The library and version names by version index, those that the loader only warns about, and the versions that the file defines. -/
def names (number : ByteArray → Nat → Nat → Nat) (b : ByteArray) (ss : List Mapping.Segment) (ts : Tags) :
    Result (List (Nat × List Nat × List Nat) × List Nat × List (Nat × List Nat)) := do
  let (versions,optional) ← match ts.lookup 0x6ffffffe, ts.lookup 0x6fffffff, ts.lookup 5 with
    | none, none, _ => pure ([],[])
    | some p, some n, some s =>
      let some strings := mapRange ss b.size s 1 | throw "unmapped dynamic strings"
      needs number b ss strings p n
    | _, _, _ => throw "incomplete version tags"
  let own ← match ts.lookup 0x6ffffffc, ts.lookup 0x6ffffffd, ts.lookup 5 with
    | none, none, _ => pure []
    | some p, some n, some s =>
      let some strings := mapRange ss b.size s 1 | throw "unmapped dynamic strings"
      defs number b ss strings p n
    | _, _, _ => throw "incomplete version tags"
  return (versions,optional,own)

/-- The dynamic tags up to DT_NULL. DT_NEEDED and DT_AUXILIARY can repeat. -/
def directory (m : Machine) (b : ByteArray) (s : Mapping.Segment) : Result Tags := do
  let w := m.word
  let all := (List.range (s.filesz/(2*w))).map fun i => (m.read b (s.offset+2*w*i) w,m.read b (s.offset+2*w*i+w) w)
  let ts := all.takeWhile (·.1 != 0)
  require (ts.length < all.length) "unterminated dynamic section"
  let single := (ts.filter fun t => t.1 != 1 && t.1 != 0x7ffffffd).map (·.1)
  require (single.eraseDups.length == single.length) "repeated dynamic tag"
  return ts

/-- All but the index of the relocations by site. -/
private def parse (b : ByteArray) (machine : Machine) (startup : Option (Nat × Nat)) : Result View := do
  let f := machine.format
  let w := machine.word
  let number := machine.read
  require (b.size ≥ f.header && (List.range 7).all (fun i => bytes b i == ((f.ident[i]?).getD 0).toNat) &&
    number b 18 2 == machine.code && number b (f.header-10) 2 == f.program) "invalid ELF header"
  let (start,count) := f.programs b
  require (start+f.program*count ≤ b.size) "truncated program headers"
  let rows := (List.range count).map fun i => f.readProgram b (start+f.program*i)
  let row := fun (h : Format.Program) => (⟨h.kind,h.offset,h.addr,h.filesz,h.memsz⟩ : Mapping.Segment)
  let access := rows.map fun h => (row h,h.flags,h.align)
  let ss := access.map (·.1)
  let physical := rows.map fun h => (row h,h.load)
  require (layoutOk ss b.size) "overlapping load segments"
  let (ts,direct) ← match ss.filter (·.kind == 2), startup with
    | [dyn], none =>
      require (mapRange ss b.size dyn.vaddr dyn.filesz == some dyn.offset) "unmapped dynamic segment"
      pure (← directory machine b dyn,none)
    | [], some (first,stop) =>
      require (first ≤ stop && (stop-first) % machine.relocation == 0) "invalid startup relocations"
      if first == stop then pure ([],none) else
        let some off := mapRange ss b.size first (stop-first) | throw "unmapped startup relocations"
        pure ([],some ⟨first,off,stop-first⟩)
    | _, _ => throw "expected one dynamic segment or none"
  let packed ← table b ss ts 36 35 37 w
  let some sites := if f == {} then readLoaded (payload b packed) else some (readWire w f.big (payload b packed))
    | throw "invalid packed relocations"
  let mut packedEntries := []
  for p in sites do
    let some off := mapRange ss b.size p w | throw "unmapped packed relocation"
    packedEntries := ⟨p,machine.number .relative,0,number b off w⟩ :: packedEntries
  let main ← (if machine.inPlace then table b ss ts 17 18 19 machine.relocation else table b ss ts 7 8 9 machine.relocation)
  let jumps ← match ts.lookup 23, ts.lookup 2, ts.lookup 20 with
    | none, none, none => pure direct
    -- LLD writes an empty table without an address.
    | some _, some 0, some _ => pure direct
    | some p, some n, some kind =>
      require (kind == if machine.inPlace then 17 else 7) "unexpected kind of PLT relocations"
      let some off := mapRange ss b.size p n | throw "unmapped PLT relocations"
      pure (some ⟨p,off,n⟩)
    | _, _, _ => throw "incomplete PLT tags"
  let entries := packedEntries ++ rela machine b ss main ++ rela machine b ss jumps
  let (versions,optional,own) ← names number b ss ts
  -- The loader does not need them. Without a table, no first header holds a large count.
  require (f.sections b == 0 || f.sections b+f.section_*f.sectionCount b ≤ b.size) "truncated section headers"
  -- No name is longer than the file, whatever the header says.
  let interp := (ss.find? (·.kind == 3)).map fun s => (List.range (min s.filesz b.size)).map fun i => bytes b (s.offset+i)
  return {machine, kind := number b 16 2, start := number b 24 w, segments := ss, access, physical, tags := ts, interp, entries
          sites := {}, versions, optional, own}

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
  /-- The library and version that a reference asks for. -/
  version : Option (List Nat × List Nat)
  /-- The version of a definition in this file, and whether a reference
  has to name it. -/
  tag : Option (List Nat × Bool)
  deriving DecidableEq, Repr

def symbol (i : Nat) : Option Symbol := do
  let size := v.machine.format.symbol
  let p ← v.offset b ((← v.tags.lookup 6)+size*i) size
  let (name,_,_,sect,value,_) := v.machine.format.readSymbol b p
  let name ← v.string b name
  let index ← match v.tags.lookup 0x6ffffff0 with
    | none => pure 0
    | some t => (v.offset b (t+2*i) 2).map fun p => v.machine.read b p 2
  return ⟨name,sect != 0,value,v.versions.lookup index,
    if index == 0x8001 then some ([],true) else (v.own.lookup (index%0x8000)).map (·,index ≥ 0x8000)⟩

/-- The type and binding, the visibility and the size of a symbol, as stored. -/
def attributes (i : Nat) : Option (Nat × Nat × Nat) := do
  let size := v.machine.format.symbol
  let (_,info,other,_,_,n) := v.machine.format.readSymbol b (← v.offset b ((← v.tags.lookup 6)+size*i) size)
  return (info,other,n)

/-- The value which a word of the size of an address has once the loader is done,
when that is an address or a constant. -/
inductive Word where
  /-- Stays as stored. -/
  | fixed (value : Nat)
  /-- Follows the load address of this file. -/
  | moved (value : Nat)
  /-- The definition that the loader finds for a symbol row. -/
  | found (row addend : Nat)
  /-- The distance of the definition for a symbol row from the place in this
  file that the addend is the negative of. -/
  | distance (row addend : Nat)
  /-- The TLS module of a symbol row. Row zero is this file. -/
  | module (row : Nat)
  /-- The offset of a symbol in the TLS block of its module. -/
  | block (row addend : Nat)
  /-- An offset from the thread pointer. For row zero it counts from the
  start of this file's block. -/
  | thread (row addend : Nat)
  deriving DecidableEq, Repr

/-- The loader's choices: where it puts the file, and the run-time
address of each symbol row, or its thread-local module and offsets. -/
structure Choice where
  bias : Nat
  find : Nat → Nat
  module : Nat → Nat
  block : Nat → Nat
  thread : Nat → Nat

def Word.eval (c : Choice) : Word → Nat
  | .fixed n => n % 2^64
  | .moved n => (c.bias+n) % 2^64
  | .found row addend => (c.find row+addend) % 2^64
  | .distance row addend => (((c.find row : Int)+addend-c.bias) % 2^64).toNat
  | .module row => c.module row % 2^64
  | .block row addend => (c.block row+addend) % 2^64
  | .thread row addend => (c.thread row+addend) % 2^64

/-- Apply the psABI formula of the relocation at this address, if any. -/
def word (a : Nat) : Option Word :=
  match v.sites[a]? with
  | none => (v.offset b a v.machine.word).map fun p => .fixed (v.machine.format.address b p)
  | some e =>
    match v.machine.request e.code with
    | some .relative => some (.moved e.addend)
    | some .pointer => some (.found e.row e.addend)
    | some .slot => some (.found e.row 0)
    | some .jump => some (if v.machine.distant then .distance e.row e.addend else .found e.row 0)
    | some .module => some (.module e.row)
    | some .block => some (.block e.row e.addend)
    | some .thread => some (.thread e.row e.addend)
    | _ => none

/-- The span lies in one load segment with these permissions. -/
def allows (flags a n : Nat) : Bool :=
  v.access.any fun (s,f,_) => s.kind == 1 && f &&& flags == flags && s.vaddr ≤ a && a+n ≤ s.vaddr+s.memsz

/-- A boot loader that goes by physical addresses finds this span there. -/
def loadedAt (a n p : Nat) : Bool :=
  v.physical.any fun (s,q) => s.kind == 1 && s.vaddr ≤ a && a+n ≤ s.vaddr+s.memsz && q+(a-s.vaddr) == p

/-- How many bytes a relocation writes. A copy has the size of its symbol,
and a TLS descriptor is a pair of words. -/
def written (e : Entry) : Nat :=
  match v.machine.request e.code with
  | some .copy => (do
    let size := v.machine.format.symbol
    let (_,_,_,_,_,n) := v.machine.format.readSymbol b (← v.offset b ((← v.tags.lookup 6)+size*e.row) size)
    return n).getD 0
  | some r => v.machine.written r
  | none => if v.machine == .x86 && e.code == 32 then 4 else v.machine.word

/-- Whether the loader binds all functions at once. -/
def eager : Bool :=
  (v.tags.lookup 24).isSome || (v.tags.lookup 30).getD 0 &&& 8 == 8 || (v.tags.lookup 0x6ffffffb).getD 0 &&& 1 == 1

/-- What the loader writes, as addresses and sizes. For lazy binding, this
includes its own words at or after the start of the GOT and the address of its code
for descriptors, which older versions of glibc use. -/
def writes : List (Nat × Nat) :=
  v.entries.map (fun e => (e.site,v.written b e)) ++
    if v.eager then [] else
      ((v.tags.lookup 23).bind fun _ => v.tags.lookup (if v.machine == .ppc32 then 0x70000000 else 3)).toList.map
          (fun t => (if v.machine.slotHeader == 3 then t+v.machine.word else t,2*v.machine.word)) ++
        (v.tags.lookup 0x6ffffef7).toList.map fun a => (a,v.machine.word)

/-- The same in order of address. -/
def spans : Array Compare.Span := ((v.writes b).mergeSort fun s t => s.1 ≤ t.1).toArray

/-- Read a finished file. `startup` bounds the relocation table that the program itself
reads, if it has no dynamic section. No two relocations may write the same byte. -/
def read (b : ByteArray) (machine : Machine) (startup : Option (Nat × Nat)) : Result View := do
  let v ← parse b machine startup
  if Mapping.layoutOk v.segments b.size && v.machine == machine && Compare.ordered (v.spans b) then
    return {v with sites := v.entries.foldl (fun m e => m.insert e.site e) {}}
  else throw "overlapping relocations"

/-- What reading a file establishes. -/
structure Read : Prop where
  layout : Mapping.layoutOk v.segments b.size = true
  sites : v.sites = v.entries.foldl (fun m e => m.insert e.site e) {}
  order : Compare.ordered (v.spans b) = true

variable {v b} in
/-- No two writes of the loader share a byte. -/
theorem Read.apart (r : v.Read b) : (v.writes b).Pairwise fun s t => s.1+s.2 ≤ t.1 ∨ t.1+t.2 ≤ s.1 := by
  have h := r.order
  have sorted : (v.spans b).toList.Pairwise fun s t => s.1+s.2 ≤ t.1 ∨ t.1+t.2 ≤ s.1 := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj lt
    have := Compare.ordered_le h lt (by simpa using hj)
    rw [getElem!_pos _ i (by simpa using hi),getElem!_pos _ j (by simpa using hj)] at this
    exact .inl (by simpa using this)
  exact (List.Perm.pairwise_iff (fun h => h.symm) (by simpa [spans] using List.mergeSort_perm _ _)).mp sorted

variable {v b} in
/-- To know that the loader leaves a place alone, it is enough to look nearby. -/
theorem Read.beside (r : v.Read b) {a n : Nat}
    (near : ∀ w ∈ Compare.beside (v.spans b) a n, w.1+w.2 ≤ a ∨ a+n ≤ w.1) :
    ∀ w ∈ v.writes b, w.1+w.2 ≤ a ∨ a+n ≤ w.1 := fun w hw =>
  (Compare.beside_spec r.order a n (by simpa [spans] using hw)).elim (near w) id

variable {v b} in
theorem read_sound {m : Machine} {startup : Option (Nat × Nat)} (ok : read b m startup = .ok v) :
    v.Read b ∧ v.machine = m := by
  unfold read at ok
  cases h : parse b m startup with
  | error => simp [h,bind,Except.bind] at ok
  | ok w =>
    simp only [h,bind,Except.bind] at ok
    split at ok
    next yes =>
      cases ok
      simp only [Bool.and_eq_true,beq_iff_eq] at yes
      exact ⟨⟨yes.1.1,rfl,yes.2⟩,yes.1.2⟩
    next => contradiction

variable {v b} in
/-- The dynamic section leads to the tags and versions of the view. -/
theorem read_dynamic {m : Machine} (ok : read b m none = .ok v) :
    ∃ s, v.segments.filter (·.kind == 2) = [s] ∧ directory m b s = .ok v.tags ∧
      names m.read b v.segments v.tags = .ok (v.versions,v.optional,v.own) ∧ v.machine = m := by
  unfold read at ok
  obtain ⟨w,parsed,ok⟩ := CoreLink.bind_ok.mp ok
  split at ok
  case isFalse => cases ok
  cases ok
  dsimp only
  unfold parse at parsed
  dsimp only at parsed
  obtain ⟨_,_,parsed⟩ := CoreLink.bind_ok.mp parsed
  split at parsed
  case h_2 no => simp at no
  case h_3 =>
    obtain ⟨_,_,parsed⟩ := CoreLink.bind_ok.mp parsed
    obtain ⟨_,_,parsed⟩ := CoreLink.bind_ok.mp parsed
    cases parsed
  rename_i s found _
  obtain ⟨_,_,parsed⟩ := CoreLink.bind_ok.mp parsed
  obtain ⟨_,_,parsed⟩ := CoreLink.bind_ok.mp parsed
  obtain ⟨_,_,parsed⟩ := CoreLink.bind_ok.mp parsed
  obtain ⟨ts,led,parsed⟩ := CoreLink.bind_ok.mp parsed
  obtain ⟨x,same,parsed⟩ := CoreLink.bind_ok.mp parsed
  cases same
  obtain ⟨_,_,parsed⟩ := CoreLink.bind_ok.mp parsed
  split at parsed
  case h_2 => cases parsed
  obtain ⟨_,_,parsed⟩ := CoreLink.bind_ok.mp parsed
  obtain ⟨_,_,parsed⟩ := CoreLink.bind_ok.mp parsed
  split at parsed
  case h_4 => obtain ⟨_,no,_⟩ := CoreLink.bind_ok.mp parsed; cases no
  case h_3 =>
    obtain ⟨_,_,parsed⟩ := CoreLink.bind_ok.mp parsed
    split at parsed
    case h_2 => obtain ⟨_,no,_⟩ := CoreLink.bind_ok.mp parsed; cases no
    obtain ⟨_,_,parsed⟩ := CoreLink.bind_ok.mp parsed
    obtain ⟨⟨_,_,_⟩,found_,parsed⟩ := CoreLink.bind_ok.mp parsed
    obtain ⟨_,_,parsed⟩ := CoreLink.bind_ok.mp parsed
    cases parsed
    exact ⟨s,found,led,found_,rfl⟩
  all_goals
    obtain ⟨_,_,parsed⟩ := CoreLink.bind_ok.mp parsed
    obtain ⟨⟨_,_,_⟩,found_,parsed⟩ := CoreLink.bind_ok.mp parsed
    obtain ⟨_,_,parsed⟩ := CoreLink.bind_ok.mp parsed
    cases parsed
    exact ⟨s,found,led,found_,rfl⟩

/-- The loader clears this span, or the file stores zeros there. -/
def zeros (a n : Nat) : Bool :=
  (v.access.any fun (s,_,_) => s.kind == 1 && s.vaddr+s.filesz ≤ a && a+n ≤ s.vaddr+s.memsz) ||
    match v.offset b a n with
    | some p => (b.extract p (p+n)).data.all (· == 0)
    | none => n == 0

/-- The TLS template, as address, stored size, total size and alignment. -/
def template : Option (Nat × Nat × Nat × Nat) :=
  (v.access.find? (·.1.kind == 7)).map fun (s,_,a) => (s.vaddr,s.filesz,s.memsz,a)

/-- The code addresses of the unwind table of ARM, in order. Each is a distance of 31
bits from its place. -/
def exidx : List Nat :=
  ((v.segments.filter (·.kind == 0x70000001)).flatMap fun s => (List.range (s.filesz/8)).map fun i =>
    let raw := v.machine.read b (s.offset+8*i) 4 % 2^31
    (s.vaddr+8*i+raw+if raw < 2^30 then 0 else v.machine.space-2^31) % v.machine.space)

/-- The table for unwinding: the address of `.eh_frame`, then rows with
absolute addresses. Entries are 4-byte offsets from the table. LLD leaves space behind them
if it drops rows for the same address, and the unwinder only reads as many as the count says. -/
def unwind : Option (Nat × Array Unwind.Row) := do
  let s ← v.segments.find? (·.kind == 0x6474e550)
  let p ← v.offset b s.vaddr s.filesz
  let space := v.machine.space
  let number := v.machine.read
  let far := fun (base q : Nat) => (base+number b q 4+if number b q 4 < 2^31 then 0 else space-2^32) % space
  -- Version 1, a PC-relative pointer, a 4-byte count and offsets from the table.
  if s.filesz < 12 || Elf.number b p 4 != 0x3b031b01 || s.filesz < 12+8*number b (p+8) 4 then none
  return (far (s.vaddr+4) (p+4),(Array.range (number b (p+8) 4)).map fun i =>
    (far s.vaddr (p+12+8*i),far s.vaddr (p+16+8*i)))

end View

/-- Section contents with the relocated bits cleared. The rest of an
instruction stays, such as its operation and registers. -/
def clear (m : Machine) (data : ByteArray) (rs : List Reloc) : ByteArray :=
  rs.foldl (fun d r =>
    match m.rule r.code with
    | some k =>
      let word := m.store k.width (k.erase (m.read d r.offset k.width))
      (List.range k.width).foldl (fun d i => d.set! (r.offset+i) word.data[i]!) d
    | none => d) data

namespace Image
variable (x : Image)

/-- The access that contents get. FLAGS in a script can take some away, as
Linux does for data that it makes read-only itself. -/
def access (a : Nat) (c : Contribution) : Nat :=
  let own := 4 + (if c.writes then 2 else 0) + if c.code then 1 else 0
  match x.plan.options.script.bind (·.headers) with
  | none => own
  | some _ => ((x.layout.segments.find? fun s => s.kind == 1 && s.addr ≤ a && a+c.size ≤ s.addr+s.memsz).map
      fun s => own &&& s.flags).getD own

/-- The run-time address of a symbol plus an addend. -/
def target (k : Key) (addend : Int) : View.Word :=
  if x.plan.dynamic k then .found ((x.tables.rowOf[k]?).getD 0) (addend % x.machine.space).toNat
  else if x.plan.moves k then .moved ((x.symbol k+addend) % x.machine.space).toNat
  else .fixed ((x.symbol k+addend) % x.machine.space).toNat

/-- The address of a symbol inside this file. For a loader-bound name
this is a PLT entry or a copy, which the file publishes for everyone. -/
def here (k : Key) (addend : Int) : View.Word :=
  let n := ((x.symbol k+addend) % x.machine.space).toNat
  if x.plan.options.kind.pic && (x.plan.dynamic k || x.plan.moves k) then .moved n else .fixed n

/-- The word stands for the symbol: the loader's choice, or the
published stand-in for it. -/
def denotes (w : Option View.Word) (k : Key) (addend : Int) : Prop :=
  (w = some (x.target k addend) ∧ (x.plan.dynamic k = true → (x.tables.rowOf[k]?).isSome = true)) ∨ (x.symbol k ≠ 0 ∧ w = some (x.here k addend))

instance (w : Option View.Word) (k : Key) (addend : Int) : Decidable (x.denotes w k addend) := by
  unfold denotes; infer_instance

/-- What the words of a thread-local GOT entry stand for. The program
itself is module one, and its own offsets are known in advance. -/
def threadWords (s : Slot) (k : Key) : List View.Word :=
  let row := (x.tables.rowOf[k]?).getD 0
  let inTemplate := (((x.symbol k : Int)-x.layout.template) % x.machine.space).toNat
  let inBlock := (((x.symbol k : Int)-x.layout.block) % x.machine.space).toNat
  let self := if x.plan.shared then View.Word.module 0 else .fixed 1
  match s with
  | .threadOffset =>
    [if x.plan.dynamic k then .thread row 0 else if x.plan.shared then .thread 0 inTemplate
      else .fixed (((x.symbol k : Int)-x.layout.thread) % x.machine.space).toNat]
  | .general => if x.plan.dynamic k then [.module row,.block row 0] else [self,.fixed inBlock]
  | .module => [self,.fixed 0]
  | _ => []

/-- Places that keep their bytes from the file while the program runs: sections that the
program does not write and the PLT. -/
def constant : List (Nat × Nat) :=
  ((List.range x.plan.atoms.size).filterMap fun i =>
    let c := x.plan.atoms[i]!.data
    if c.writes || c.zero || c.size == 0 then none else some (x.layout.atoms[i]!,c.size)) ++
  ((List.range (x.plan.calls.size+x.plan.resolvers.size)).map fun n => (x.stub n,x.machine.stubSize)) ++
  if x.plan.calls.isEmpty then [] else [(x.plt.start,x.machine.lazySize x.plan.calls.size)]

/-- Zero-filled sections, which the program finds empty. Thread-local ones are only a size. -/
def cleared : List (Nat × Nat) :=
  (List.range x.plan.atoms.size).filterMap fun i =>
    let c := x.plan.atoms[i]!.data
    if c.zero && !c.tls && c.size != 0 then some (x.layout.atoms[i]!,c.size) else none

/-- The definitions that other modules can see, besides copies. -/
def exports : HashSet Key := HashSet.ofList (exported x.plan.options x.plan.link)

/-- The row is one of these exports, a copy or the name of a version. -/
def publishes (exports : HashSet Key) (row : Row) : Bool :=
  match row.source with
  | .key k => exports.contains k
  | .copy i => i < x.plan.copies.size
  | .version => !x.plan.options.lazy
  | .none => false

/-- Fields in other sections and the words of the GOT. The loader writes all of one, or
leaves it alone. -/
def variables : List (Nat × Nat) :=
  (x.fields.toList.filterMap fun f =>
    if x.plan.atoms[f.atom]!.data.writes && f.rule.width != 0 then some (f.addr,f.rule.width) else none) ++
  x.plan.slots.toList.flatMap fun (s,k,n) =>
    if s == .address then [(x.word n,x.machine.word)] else
      (List.range (x.threadWords s k).length).map fun i => (x.word (n+i),x.machine.word)

/-- The request that the loader finds for a TLS descriptor. -/
def descriptor (k : Key) (n : Nat) : Entry :=
  if x.plan.dynamic k then ⟨x.word n,x.machine.number .descriptor,(x.tables.rowOf[k]?).getD 0,0⟩
  else ⟨x.word n,x.machine.number .descriptor,0,(((x.symbol k : Int)-x.layout.template) % x.machine.space).toNat⟩

/-- What the slot of an imported function holds once it is bound. -/
def bound (k : Key) (n : Nat) : View.Word :=
  if x.plan.distant k then .distance ((x.tables.rowOf[k]?).getD 0) ((-((x.stub n : Int)+4)) % x.machine.space).toNat
  else x.target k 0

/-- The place that a field refers to is part of the output. Unwind records
can move apart, so only the start of their section can have a label. -/
def anchored (k : Key) : Bool :=
  match x.plan.place k with
  | .inside f n off => x.layout.located.contains (f,n) &&
      (off == 0 || !Frames.named x.plan.link.source.files[f]!.sections[n]!)
  | _ => true

/-- Each frame description in the inputs, with the final address of the
code that it names. -/
def frames : Result (Array Frames.Row) := do
  let mut out := #[]
  for i in [:x.plan.atoms.size] do
    let a := x.plan.atoms[i]!
    if !Frames.named a.data then continue
    for r in ← Frames.records a.data x.machine do
      let some cie := r.cie | continue
      let s ← r.subject
      let code := (((x.symbol (x.plan.link.key a.file s.symbol) : Int)+s.addend) % x.machine.space).toNat
      let size ← Frames.extent a.data.data (← Frames.encoding a.data.data cie x.machine) (r.start+8) x.machine
      out := out.push ⟨code,size,x.layout.atoms[i]!+r.start⟩
  return out

/-- Searching for the start of each function that is not empty finds a
record of it. -/
def findable (rows : Array Unwind.Row) (fs : Array Frames.Row) : Bool :=
  let known : HashMap Nat Nat := fs.zipIdx.foldl (fun m (f,i) => m.insert f.record i) {}
  fs.all fun f => f.size == 0 ||
    let hit := Unwind.lookup rows f.code
    hit.1 == f.code && ((known[hit.2]?).bind (fs[·]?)).any fun g =>
      g.code == f.code && g.size != 0 && g.record == hit.2

def fieldKey (f : Field) : Key := x.plan.link.key (x.plan.atoms[f.atom]!).file f.reloc.symbol

/-- A fixed-address program refers to a name that nothing defined, from
storage that the loader does not change. -/
def absent (f : Field) : Prop :=
  x.plan.place (x.fieldKey f) = .missing ∧ x.plan.options.kind = .exec ∧ (x.plan.atoms[f.atom]!).data.writes = false

instance (f : Field) : Decidable (x.absent f) := by unfold absent; infer_instance

/-- The rows of symbols that the loader has to look up. -/
def asked : HashSet Nat := x.tables.rowOf.toList.foldl (fun s (k,row) => if x.plan.dynamic k then s.insert row else s) {}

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
    | .inside .. | .absolute _ | .layout _ => true
    | .shared l i => (x.plan.copyAt.contains (l,x.plan.link.source.libraries[l]!.symbols[i]!.value)) &&
        x.plan.kind k ≤ 1
    | _ => false
  ⟨letters (splitVersion (x.plan.label k)).1,regular,x.published k,x.wantedVersion k,
    -- Other names, such as library copies, never have a version of ours.
    match x.plan.place k with
      | .inside .. | .absolute _ | .layout _ => (ownVersion x.plan k).bind fun (v,hidden) =>
        -- Without any version there is no table to hide a name in.
        if v.isEmpty && x.tables.versions.isEmpty then none else some (letters v,hidden)
      | _ => none⟩

/-- All memory with contents of its own, apart from the headers. -/
def spans : List (Nat × Nat) :=
  let own := x.layout.sections.toList.flatMap fun s =>
    if !s.solid then [] else
    s.made.toList.map (fun (_,off,size) => (s.addr+off,size)) ++ s.data.toList.map (fun (off,d) => (s.addr+off,d.size)) ++
      s.pieces.toList.map fun (a,off) => (s.addr+off,x.plan.atoms[a]!.data.size)
  own.mergeSort fun a b => decide (a.1 < b.1 || (a.1 == b.1 && a.2 ≤ b.2))

end Image

/-- A definition chosen for a name really has that name. -/
def Global.honest (r : Resolved) (g : Global) : Prop :=
  match g.owner with
  | .regular f i => g.name ∈ definedNames r.files[f]!.symbols[i]!.name ∧ r.files[f]!.symbols[i]!.location ≠ .undefined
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
  machine : v.machine = x.machine
  /-- Fixed programs keep their addresses, and others can move. -/
  kind : v.kind = x.plan.options.fileType ((v.segments.filter (·.kind == 1)).map (·.vaddr))
  start : v.start = x.entryPoint
  interp : v.interp = x.plan.options.interp.map fun s => (s.toUTF8.push 0).toList.map UInt8.toNat
  /-- Different contents never share memory. -/
  headers : v.segments = v.access.map (·.1)
  apart : CoreLink.Layout.separate 0 x.spans = true
  /-- Input bits outside relocated fields are copied, and zero-filled
  storage starts out as zero. -/
  copied : ∀ i ∈ List.range x.plan.atoms.size,
    let c := x.plan.atoms[i]!.data
    let a := x.layout.atoms[i]!
    if c.tls && c.zero then ∃ t ∈ v.template, t.1+t.2.1 ≤ a ∧ a+c.size ≤ t.1+t.2.2.1
    else if c.zero || c.size == 0 then v.zeros b a c.size = true
    else ∃ p ∈ v.offset b a c.size,
      (clear x.machine (b.extract p (p+c.size)) c.relocs.toList).data = (clear x.machine c.data c.relocs.toList).data
  /-- Symbols of a section count from where it is. -/
  located : ∀ i ∈ List.range x.plan.atoms.size, let a := x.plan.atoms[i]!
    x.layout.located[(a.file,a.data.index)]? = some x.layout.atoms[i]!
  /-- Contents have at least the access and alignment that they ask for. An empty section can lie outside of every load. -/
  access : ∀ i ∈ List.range x.plan.atoms.size,
    let c := x.plan.atoms[i]!.data
    let a := x.layout.atoms[i]!
    a % c.align = 0 ∧ (c.size == 0 || c.tls && c.zero || v.allows (x.access a c) a c.size) = true
  /-- Each section has the load address that a script gives it. -/
  physical : ∀ s ∈ x.layout.sections.toList, s.solid = true → s.size ≠ 0 → v.loadedAt s.addr s.size s.load = true
  /-- The placement script ran to its end on this layout, and the values
  that it reads early are the final ones. -/
  script : ∀ f ∈ x.script, f.Holds x.layout
  /-- Data statements and fill patterns are in the file. -/
  literal : ∀ s ∈ x.layout.sections.toList, s.zero = false → ∀ d ∈ s.data.toList,
    ∃ p ∈ v.offset b (s.addr+d.1) d.2.size, (b.extract p (p+d.2.size)).data = d.2.data
  /-- The loader can protect the RELRO range, which ends at a page
  boundary, and no data which stays writable is inside. -/
  relro : ∀ s ∈ v.segments, s.kind = 0x6474e552 → v.allows 2 s.vaddr s.memsz = true ∧
    (s.vaddr+s.memsz) % x.plan.options.pageSize = 0 ∧
    ∀ t ∈ x.layout.sections.toList, t.region = .data → t.addr+t.size ≤ s.vaddr ∨ s.vaddr+s.memsz ≤ t.addr
  /-- A slot that is written at the first call is outside. -/
  sealed : ∀ s ∈ v.segments, s.kind = 0x6474e552 → ∀ e ∈ v.entries, v.machine.request e.code = some .jump →
    v.eager = true ∨ s.vaddr+s.memsz ≤ e.site ∨ e.site+v.machine.word ≤ s.vaddr
  /-- Each field holds its ABI value, which fits. -/
  fields : ∀ f ∈ x.fields.toList, f.rule.holds f.value = true ∧
    ∃ p ∈ v.offset b f.addr f.rule.width, f.rule.shows (x.machine.read b p f.rule.width) f.value = true
  /-- A field lies inside its section, which has contents in the file. -/
  inside : ∀ f ∈ x.fields.toList, let c := x.plan.atoms[f.atom]!.data
    f.atom < x.plan.atoms.size ∧ c.zero = false ∧ x.layout.atoms[f.atom]! ≤ f.addr ∧
      f.addr+f.rule.width ≤ x.layout.atoms[f.atom]!+c.size
  /-- The two labels of a distance move together, so it survives loading. -/
  labels : ∀ f ∈ x.fields.toList, f.rule.value = .difference →
    ∃ s ∈ f.reloc.less, let k := x.plan.link.key (x.plan.atoms[f.atom]!).file s
      x.anchored k = true ∧ x.plan.dynamic k = false ∧ x.plan.dynamic (x.fieldKey f) = false ∧
        x.plan.moves k = x.plan.moves (x.fieldKey f)
  anchors : ∀ f ∈ x.fields.toList, x.anchored (x.fieldKey f) = true
  /-- Reading the unwind records in sequence, as startup code asks libgcc
  to, passes every record before the zero word at the end. -/
  stream : ∀ s ∈ x.layout.parts[".eh_frame"]?, ∃ p ∈ v.offset b s.1 s.2,
    Unwind.walk x.machine b s.2 p = some (p+s.2-4)
  /-- The thread pointer lies where the ABI puts it next to the template. -/
  thread : ∀ t ∈ v.template, x.layout.template = t.1 ∧
    x.layout.thread = x.machine.threadPointer t.1 t.2.2.1 t.2.2.2 ∧
    x.layout.block = t.1+x.machine.blockBias ∧ t.1 % t.2.2.2 = 0
  /-- Symbols of a thread-local section count from its place in the template, whose stored part
  has all initialized ones. -/
  threadLocal : ∀ i ∈ List.range x.plan.atoms.size, let a := x.plan.atoms[i]!
    a.data.tls = true → a.data.size ≠ 0 → x.layout.located[(a.file,a.data.index)]? = some x.layout.atoms[i]! ∧
      ∀ t ∈ v.template, t.1 ≤ x.layout.atoms[i]! ∧
        x.layout.atoms[i]!+a.data.size ≤ t.1+if a.data.zero then t.2.2.1 else t.2.1
  /-- Address words in the inputs mean the same after loading. Read-only
  storage can only say that a weak name was absent from the link. -/
  words : ∀ f ∈ x.fields.toList, f.rule.pointer x.machine.word = true →
    x.denotes (v.word b f.addr) (x.fieldKey f) f.reloc.addend ∨
      x.absent f ∧ v.word b f.addr = some (.fixed (f.reloc.addend % x.machine.space).toNat)
  /-- Other address fields only name symbols that cannot move. -/
  narrow : ∀ f ∈ x.fields.toList, f.rule.value = .address → f.rule.pointer x.machine.word = false →
    x.here (x.fieldKey f) 0 = .fixed (x.symbol (x.fieldKey f) % x.machine.space)
  /-- A distance from the code or the GOT survives loading, as both
  ends move together. So does a position in a page, as the loader moves
  the file by whole pages. A missing weak function has no such address. -/
  near : x.plan.options.kind.pic = true → ∀ f ∈ x.fields.toList,
    f.rule.value.distance = true ∨ f.rule.value ∈ [.branch,.branchFromTable] →
      let k := x.fieldKey f
      x.plan.place k = .missing ∨ x.plan.moves k = true ∨ x.symbol k ≠ 0 ∧ x.plan.dynamic k = true ∨
        (f.rule.value ∈ [.branch,.branchFromTable] ∧ x.callAt.contains k = true)
  /-- Address entries of the GOT mean the symbol that they stand for. -/
  slots : ∀ s ∈ x.plan.slots.toList, s.1 = .address → x.denotes (v.word b (x.word s.2.2)) s.2.1 0
  /-- Thread-local GOT entries hold the module and offsets of their symbol. -/
  threads : ∀ s ∈ x.plan.slots.toList, s.1 ≠ .address → s.1 ≠ .descriptor →
    (s.1 ≠ .module → x.plan.dynamic s.2.1 = true → (x.tables.rowOf[s.2.1]?).isSome = true) ∧
      ∀ w ∈ (x.threadWords s.1 s.2.1).zipIdx, v.word b (x.word (s.2.2+w.2)) = some w.1
  descriptors : ∀ s ∈ x.plan.slots.toList, s.1 = .descriptor →
    (x.plan.dynamic s.2.1 = true → (x.tables.rowOf[s.2.1]?).isSome = true) ∧
      v.sites[x.word s.2.2]? = some (x.descriptor s.2.1 s.2.2)
  /-- No code is in a place where erratum 843419 could matter. -/
  erratum : x.plan.options.erratum = true → ∀ s ∈ v.access, s.1.kind = 1 → s.2.1 &&& 1 ≠ 0 →
    AArch64.sturdy b s.1.offset (s.1.offset+s.1.filesz) s.1.vaddr = true
  /-- The unwinder finds the record of each function in the inputs. -/
  unwind : x.layout.has ".eh_frame_hdr" = true → ∃ t ∈ v.unwind b, ∃ fs ∈ x.frames.toOption,
    t.1 = x.layout.addr ".eh_frame" ∧ t.2.size ≠ 0 ∧ Unwind.sorted t.2 = true ∧ Image.findable t.2 fs = true
  /-- An unwinder can search the table of ARM by halves. -/
  indexed : (v.exidx b).Pairwise (· ≤ ·)
  /-- The jump slot of a PLT entry receives the function's address,
  never the address of the entry itself. -/
  jumps : ∀ s ∈ x.plan.calls.toList.zipIdx, x.plan.dynamic s.1 = true ∧ (x.tables.rowOf[s.1]?).isSome = true ∧
    v.word b (x.jumpSlot s.2) = some (x.bound s.1 s.2)
  /-- The loader performs exactly the planned relocations, each at its
  own writable place. -/
  planned : ∀ e ∈ (x.entries ++ x.jumps).toList, v.sites[e.site]? = some e
  once : v.entries.length = x.entries.size+x.jumps.size ∧ v.sites.size = v.entries.length
  /-- It performs no others. -/
  accounted : ∀ e ∈ v.entries, x.sites[e.site]? = some e
  writable : ∀ e ∈ v.entries, v.allows 2 e.site (v.written b e) = true
  /-- Each loader-bound name asks for its own library and version. -/
  symbols : ∀ r ∈ x.tables.rowOf.toList, v.symbol b r.2 = some (x.wantedSymbol r.1)
  attributes : ∀ r ∈ x.tables.rowOf.toList, let row := x.tables.rows[r.2]!
    v.attributes b r.2 = some (16*row.binding+row.kind,row.visibility,row.size)
  /-- The loader looks up nothing that is bound inside the file. A copy names the variable
  that the file itself then defines. -/
  lookups : ∀ e ∈ v.entries, e.row = 0 ∨ v.machine.request e.code = some .copy ∨ x.asked.contains e.row = true
  /-- The loader takes row zero for the file itself. -/
  numbered : ∀ r ∈ x.tables.rowOf.toList, r.2 ≠ 0
  owners : ∀ g ∈ x.plan.link.source.globals.toList, g.honest x.plan.link.source
  needed : (v.tags.filter (·.1 == 1)).map (fun t => v.string b t.2) =
    x.plan.link.source.libraries.toList.map fun l => some (letters l.soname)
  /-- Both hash tables find every name at its row. -/
  hashed : x.plan.options.static = false → Hash.check x.machine b v.segments v.tags (x.tables.rows.toList.map fun r => letters r.name)
    ((List.range x.tables.rows.size).filter fun i => x.tables.rows[i]!.defined) = true
  directory : v.tags = x.dynamic.dropLast
  constant : ∀ s ∈ x.constant, ∀ w ∈ v.writes b, w.1+w.2 ≤ s.1 ∨ s.1+s.2 ≤ w.1
  quiet : ∀ s ∈ x.variables, v.sites[s.1]? = none → ∀ w ∈ v.writes b, w.1+w.2 ≤ s.1 ∨ s.1+s.2 ≤ w.1
  cleared : ∀ s ∈ x.cleared, ∀ w ∈ v.writes b, w.1+w.2 ≤ s.1 ∨ s.1+s.2 ≤ w.1
  /-- An import is weak if no object needs it, and has no restricted visibility. -/
  imports : ∀ r ∈ x.tables.rowOf.toList, (x.wantedSymbol r.1).defined = false → let row := x.tables.rows[r.2]!
    row.binding = (if x.plan.link.source.globals[r.1]!.firm then 1 else 2) ∧ row.visibility = 0
  /-- The file publishes its exports and copies of library data, and defines nothing else. -/
  exports : (∀ k ∈ exported x.plan.options x.plan.link, (x.tables.rowOf[k]?).isSome = true) ∧
    ∀ row ∈ x.tables.rows.toList, row.defined = true → x.publishes x.exports row = true
  /-- Each PLT entry has the code that jumps through its slot. -/
  stubs : ∀ n ∈ List.range (x.plan.calls.size+x.plan.resolvers.size),
    (x.machine = .x86 → CoreLink.Patch.Fit.within .signed 32 ((x.jumpSlot n : Int)-(x.stub n+10)) = true) ∧ ∃ p ∈ v.offset b (x.stub n) x.machine.stubSize,
      (b.extract p (p+x.machine.stubSize)).data = (Plt.entry x.plt x.machine (x.stub n) (x.jumpSlot n) ((x.plan.calls[n]?).any x.plan.distant)).data
  /-- The code that calls the loader on x86-64 is near enough to the words that it reads. -/
  reach : x.machine = .x86 → x.plan.calls.isEmpty = false → 16*(x.plan.calls.size+1) < 2^31 ∧
    CoreLink.Patch.Fit.within .signed 32 ((x.plt.slots+8 : Int)-(x.plt.start+6)) = true ∧
      CoreLink.Patch.Fit.within .signed 32 ((x.plt.slots+16 : Int)-(x.plt.start+12)) = true
  /-- The code that calls the loader is there, and each slot leads to it at first. -/
  resolver : x.machine.eager = false → x.plan.calls.isEmpty = false →
    (∃ p ∈ v.offset b x.plt.start (x.machine.lazySize x.plan.calls.size),
      (b.extract p (p+x.machine.lazySize x.plan.calls.size)).data = (Plt.lazy x.plt x.machine).data) ∧
    ∀ n ∈ List.range x.plan.calls.size, ∃ p ∈ v.offset b (x.jumpSlot n) x.machine.word,
      x.machine.read b p x.machine.word = Plt.unbound x.plt x.machine n
  /-- Without a loader, the startup code only has to add the load address
  and call resolvers. It never looks for a symbol or a library. -/
  alone : x.plan.options.alone = true → v.interp = none ∧ (∀ t ∈ v.tags, t.1 ≠ 1) ∧
    ∀ e ∈ v.entries, (e.code = x.machine.number .relative ∧ x.plan.options.static = false ∨ e.code = x.machine.number .indirect) ∧ e.row = 0

def Sound (x : Image) (b : ByteArray) : Prop := ∃ v, View.read b x.machine x.startup = .ok v ∧ Facts x b v

private def need (p : Prop) [Decidable p] (what : String) : Result (PLift p) :=
  CoreLink.need p s!"internal error: the output fails its {what} check"

def Image.audit (x : Image) (b : ByteArray) : Result (PLift (Sound x b)) :=
  match seen : View.read b x.machine x.startup with
  | .error e => .error s!"internal error: unreadable output: {e}"
  | .ok v => do
    let kind ← need _ "kind"
    let start ← need _ "entry point"
    let interp ← need _ "interpreter"
    let headers ← need _ "program header"
    let apart ← need _ "overlap"
    let copied ← need _ "contents"
    let located ← need _ "section address"
    let access ← need _ "permission"
    let physical ← need _ "load address"
    let script ← need _ "placement script"
    let literal ← need _ "script data"
    let relro ← need _ "RELRO"
    let sealed ← need _ "late binding"
    let fields ← need _ "relocation"
    let inside ← need _ "field position"
    let labels ← need _ "label distance"
    let anchors ← need _ "reference"
    let stream ← need _ "unwind record"
    let thread ← need _ "thread pointer"
    let threadLocal ← need _ "thread-local section"
    let words ← need _ "address"
    let narrow ← need _ "short address"
    let near ← need _ "distance"
    let slots ← need _ "GOT"
    let threads ← need _ "thread-local GOT"
    let descriptors ← need _ "TLS descriptor"
    let erratum ← need _ "erratum"
    let unwind ← need _ "unwind table"
    let indexed ← need _ "unwind index"
    let jumps ← need _ "PLT"
    let planned ← need _ "dynamic relocation"
    let once ← need _ "relocation count"
    let sites := x.sites
    let accounted ← need (∀ e ∈ v.entries, sites[e.site]? = some e) "loader request"
    let writable ← need _ "relocation site"
    let symbols ← need _ "dynamic symbol"
    let attributes ← need _ "symbol attribute"
    let asked := x.asked
    let lookups ← need (∀ e ∈ v.entries, e.row = 0 ∨ v.machine.request e.code = some .copy ∨ asked.contains e.row = true) "symbol lookup"
    let numbered ← need _ "dynamic symbol number"
    let owners ← need _ "definition"
    let needed ← need _ "library list"
    let hashed ← need _ "hash table"
    let directory ← need _ "dynamic section"
    let writes := v.spans b
    let constant ← need (∀ s ∈ x.constant, ∀ w ∈ Compare.beside writes s.1 s.2, w.1+w.2 ≤ s.1 ∨ s.1+s.2 ≤ w.1)
      "relocation in constant data"
    let quiet ← need (∀ s ∈ x.variables, v.sites[s.1]? = none → ∀ w ∈ Compare.beside writes s.1 s.2,
      w.1+w.2 ≤ s.1 ∨ s.1+s.2 ≤ w.1) "neighbour of a relocation"
    let cleared ← need (∀ s ∈ x.cleared, ∀ w ∈ Compare.beside writes s.1 s.2, w.1+w.2 ≤ s.1 ∨ s.1+s.2 ≤ w.1)
      "relocation in zero-filled storage"
    let imports ← need _ "import"
    let public_ := x.exports
    let exports ← need ((∀ k ∈ exported x.plan.options x.plan.link, (x.tables.rowOf[k]?).isSome = true) ∧
      ∀ row ∈ x.tables.rows.toList, row.defined = true → x.publishes public_ row = true) "export"
    let stubs ← need _ "PLT entry"
    let reach ← need _ "PLT distance"
    let resolver ← need _ "lazy binding"
    let alone ← need _ "startup relocation"
    return ⟨v,seen,⟨(View.read_sound seen).2,kind.down,start.down,interp.down,headers.down,apart.down,copied.down,located.down,access.down,physical.down,script.down,literal.down,relro.down,sealed.down,fields.down,inside.down,labels.down,
      anchors.down,stream.down,thread.down,threadLocal.down,
      words.down,narrow.down,near.down,slots.down,threads.down,descriptors.down,erratum.down,unwind.down,indexed.down,jumps.down,planned.down,once.down,accounted.down,writable.down,symbols.down,attributes.down,lookups.down,numbered.down,owners.down,
      needed.down,hashed.down,directory.down,fun s hs => (View.read_sound seen).1.beside (constant.down s hs),
      fun s hs no => (View.read_sound seen).1.beside (quiet.down s hs no),
      fun s hs => (View.read_sound seen).1.beside (cleared.down s hs),imports.down,exports.down,stubs.down,reach.down,resolver.down,alone.down⟩⟩

end SystemLink
