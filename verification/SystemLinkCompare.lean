import SystemLinkCompareOffset
import SystemLinkCompareMoved
import SystemLinkCompareStatic
import SystemLinkCompareNear
import SystemLinkCompareFold
import SystemLinkCompareStarts
import SystemLinkCompareOrder
import LinkReferenceCfa
import LinkTlsForms

/-! Compare an x86-64 file that another linker made with the plan of our own link
of the same inputs. Placement, the PLT and the GOT can differ, and so can the
way a function is bound. Input sections must have the same contents, and each
reference must reach the same symbol.

The file has no map, so sections are found by following it: from exports, the
entry point and the initializers to whatever their references name.

If an incremental link has moved a function, its old address may hold a jump to it. -/
namespace SystemLink.Compare
open Std Relr Relr.Elf

/-- What the loader stores for a symbol. The rest is for thread-local ones: the
module, the offset in its block, the offset from the thread pointer, or a
descriptor, which has two words. -/
inductive Use where
  | address | module | block | thread | descriptor
  deriving DecidableEq, Repr

/-- The symbol row that a word stands for, if it has this use and addend. -/
def Use.row : Use → Int → View.Word → Option Nat
  | .address, n, .found row a | .block, n, .block row a | .thread, n, .thread row a =>
    if a = (n % 2^64).toNat then some row else none
  | .module, _, .module row => some row
  | _, _, _ => none

def rowAt (v : View) (b : ByteArray) (u : Use) (addend : Int) (site : Nat) : Option Nat :=
  if u = .descriptor then (v.sites[site]?).bind fun e =>
    if v.machine.request e.code = some .descriptor ∧ (e.addend : Int) = addend % 2^64 then some e.row else none
  else (v.word b site).bind (u.row addend)

/-- After loading, the word holds what the loader finds for this name, plus
the addend. The name includes the library and version that define it. -/
def Bound (x : Image) (v : View) (b : ByteArray) (u : Use) (k : Key) (addend : Int) (site : Nat) : Prop :=
  ∃ row ∈ rowAt v b u addend site, ∃ s ∈ v.symbol b row,
    s.name = (x.wantedSymbol k).name ∧ s.version = (x.wantedSymbol k).version

instance (x v b u k addend site) : Decidable (Bound x v b u k addend site) := by
  unfold Bound; infer_instance

/-- A reference of the inputs that goes through a word of the other file. -/
structure Reference (x : Image) (v : View) (b : ByteArray) where
  /-- The field that refers to the symbol, in the other file. -/
  field : Nat
  use : Use := .address
  key : Key
  addend : Int
  site : Nat
  bound : Bound x v b use key addend site

/-- Bytes near a relocation of a section that may differ from the input. -/
structure Loose (d : Contribution) where
  reloc : Reloc
  listed : reloc ∈ d.relocs
  first : Nat
  count : Nat
  near : first ≤ reloc.offset ∧ reloc.offset ≤ first+6 ∧ count ≤ 32

def Loose.has {d : Contribution} (f : Loose d) (q : Nat) : Bool := f.first ≤ q && q < f.first+f.count

/-- A relocation can have changed the byte at `q`. -/
def touched {d : Contribution} (loose : Array (Loose d)) (q : Nat) : Bool := anyNear loose Loose.first q (·.has q)

/-- The loader writes a whole field of a section at `base`. -/
def whole {d : Contribution} (loose : Array (Loose d)) (base : Nat) (w : Nat × Nat) : Bool :=
  anyNear loose (·.reloc.offset) (w.1-base) fun f => base+f.reloc.offset == w.1 && f.reloc.offset+w.2 ≤ f.first+f.count

/-- Whether the loader binds all functions at once. -/
abbrev eager (v : View) : Bool := v.eager

/-- The bits of DT_FLAGS_1 that change what the loader does with the
whole file. NOW is left to `eager`. Nothing can unload or reopen a program, and its own
startup functions always run last, so NODELETE, NOOPEN and INITFIRST only count for a shared object. -/
def manners (shared : Bool) (tags : List (Nat × Nat)) : List Nat :=
  let more := (tags.lookup 0x6ffffffb).getD 0
  let kept := (if shared then [0x8,0x20,0x40] else []) ++ [0x2,0x4,0x10,0x80,0x100,0x400,0x800,0x1000000,0x08000000]
  kept.filter fun bit => more &&& bit == bit

/-- The pages that the loader makes read-only once it is done, as their start and end.
It only protects whole pages, of 4096 bytes on x86-64. -/
def shielded (v : View) : Option (Nat × Nat) :=
  (v.segments.find? (·.kind == 0x6474e552)).map fun s =>
    (s.vaddr/4096*4096,(s.vaddr+s.memsz)/4096*4096)

/-- Linkers can be built to protect nothing unless the command asks for it. GNU ld can drop
the header for protection that PHDRS in a script lists, even then. -/
def hardened (x : Image) (v : View) : Bool :=
  x.plan.options.relro && (x.plan.options.protect && x.plan.options.script.isNone || (shielded v).isSome)

def shields (v : View) (a n : Nat) : Bool := (shielded v).any fun (p,q) => p ≤ a && a+n ≤ q

/-- No byte of the span becomes read-only. -/
def open_ (v : View) (a n : Nat) : Bool := (shielded v).all fun (p,q) => q ≤ p || a+n ≤ p || q ≤ a

/-- What the loader writes, as addresses and sizes. -/
abbrev writes (v : View) (b : ByteArray) : List (Nat × Nat) := v.writes b

def Contribution.needs (d : Contribution) : Nat :=
  4 ||| (if d.writes then 2 else 0) ||| (if d.code then 1 else 0)

/-- Initialized thread-local storage lies in the stored part of the template, and
the rest after it. -/
def inTemplate (v : View) (d : Contribution) (base : Nat) : Prop :=
  ∃ t ∈ v.template, t.2.2.2 % d.align = 0 ∧
    if d.zero then t.1+t.2.1 ≤ base ∧ base+d.size ≤ t.1+t.2.2.1 else t.1 ≤ base ∧ base+d.size ≤ t.1+t.2.1

instance (v d base) : Decidable (inTemplate v d base) := by unfold inTemplate; infer_instance

/-- Whether `f` holds below `n`. A list of the numbers would be built first. -/
def allBelow (n : Nat) (f : Nat → Bool) : Bool := (List.range n).all f

@[specialize] def allBelowDirect (n : Nat) (f : Nat → Bool) : Bool := go n 0 where
  @[specialize] go : Nat → Nat → Bool
  | 0, _ => true
  | k+1, i => f i && go k (i+1)

theorem go_eq (f : Nat → Bool) (k i : Nat) : allBelowDirect.go f k i = (List.range' i k).all f := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => rw [allBelowDirect.go,ih,List.range'_succ,List.all_cons]

@[csimp] theorem all_below : @allBelow = @allBelowDirect := by
  funext n f
  rw [allBelow,allBelowDirect,go_eq,List.range_eq_range']
/-- An input section at an address of the other file. -/
structure Contents (x : Image) (v : View) (b : ByteArray) where
  atom : Nat
  base : Nat
  loose : Array (Loose (origin x atom))
  aligned : base % (origin x atom).align = 0
  /-- The input bytes, except near relocations. -/
  copied : let d := (origin x atom)
    if d.size = 0 then True
    else if d.zero then d.tls = true ∨ v.zeros b base d.size = true ∧ v.allows (Contribution.needs d) base d.size = true
    else v.allows (Contribution.needs d) base d.size = true ∧ ∃ p ∈ v.offset b base d.size,
      allBelow d.size (fun q => bytes b (p+q) == bytes d.data q || touched loose q) = true
  thread : (origin x atom).tls = true → (origin x atom).size ≠ 0 → inTemplate v (origin x atom) base
  /-- The loader only writes whole fields of the section. -/
  kept : let d := (origin x atom)
    d.size = 0 ∨ (d.zero && d.tls) = true ∨ ∀ w ∈ writes v b, w.1+w.2 ≤ base ∨ base+d.size ≤ w.1 ∨
      whole loose base w = true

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
  loose : Array (Loose (origin x atom))
  code : Nat
  size : Nat
  at_ : Nat
  sorted : Unwind.sorted table = true
  hit : table.size ≠ 0 ∧ Unwind.lookup table code = (code,at_)
  /-- No other record starts in the function. -/
  alone : ∀ row ∈ table, row.1 ≤ code ∨ code+size ≤ row.1
  /-- Where the instructions start in the record. -/
  first : Nat
  same : ∃ p ∈ recordAt v b at_, SameRecord b (origin x atom) record loose first p

/-- A function whose old address holds a jump to it. -/
structure Moved (x : Image) (v : View) (b : ByteArray) where
  atom : Nat
  /-- The place in the input section where the function starts. -/
  off : Nat
  relay : Relay v b (writes v b)
  /-- The section in `contents`. -/
  index : Nat := 0

/-- The old address leads to the function in its section. -/
def Moved.lands {x : Image} {v : View} {b : ByteArray} (contents : Array (Contents x v b)) (m : Moved x v b) : Bool :=
  contents[m.index]?.any fun s => s.atom == m.atom && s.base+m.off == m.relay.body

structure Report (x : Image) (v : View) (b : ByteArray) (table : Array Unwind.Row) where
  references : Array (Reference x v b) := #[]
  /-- References to code and data of the file itself. -/
  local_ : Nat := 0
  /-- Where each input section lies in the other file. -/
  sections : HashMap Nat Nat := {}
  contents : Array (Contents x v b) := #[]
  frames : Array (Frame x v b table) := #[]
  /-- By old address and input section. Folded functions share an old address. -/
  moved : HashMap (Nat × Nat) (Moved x v b) := {}
  /-- The places in code whose address the program can see, as an input section,
  an offset and the address. -/
  taken : Array ((Nat × Nat) × Nat) := #[]
  /-- The addresses of names that the linker defines. -/
  edges : HashMap String Nat := {}

/-! ## Reading the other file -/

/-- What the command lets a linker do that the plan does not. -/
structure Freedom where
  folds : Option Folding := none
  /-- Change the order of the sections in a table. -/
  shuffles : Bool := false

structure Context where
  freedom : Freedom
  x : Image
  v : View
  b : ByteArray
  /-- The atom that holds each input section. -/
  atoms : HashMap (Nat × Nat) Nat
  /-- The rows of each name in the dynamic symbol table. -/
  rows : HashMap (List Nat) (List Nat)
  /-- What the loader writes, in order. -/
  writes : Array Span
  ordered : ordered writes = true
  all : ∀ w ∈ SystemLink.Compare.writes v b, w ∈ writes
  /-- The search table of the unwinder. -/
  table : Array Unwind.Row
  sorted : Unwind.sorted table = true
  /-- The frame descriptions of each input section, with their own section
  and header. -/
  frames : HashMap Nat (List (Nat × Frames.Record × Frames.Record))
  /-- The bounds of the relocations that a static program applies itself. -/
  startup : Option (Nat × Nat)
  /-- Where unwind records start, in a static program that registers them itself. -/
  records : Option (HashSet Nat)
  /-- The processor features that all inputs share, found once. -/
  features : {n : Nat // n = SystemLink.features x.plan}
  /-- How Bald sorts the files, to try that order instead of our own. -/
  ranks : Array Nat

/-- Look only at the writes nearby. -/
def Context.still (c : Context) (a n flags : Nat) : Option (PLift (Fixed c.v (SystemLink.Compare.writes c.v c.b) a n flags)) :=
  if h : c.v.allows flags a n = true ∧
      (c.v.access.any fun (s,f,_) => s.kind == 1 && f &&& 2 != 0 && s.vaddr < a+n && a < s.vaddr+s.memsz) = false ∧
      ∀ w ∈ beside c.writes a n, w.1+w.2 ≤ a ∨ a+n ≤ w.1 then
    some ⟨h.1,h.2.1,fun w hw => (beside_spec c.ordered a n (c.all w hw)).elim (h.2.2 w) id⟩
  else none

/-- Nothing can change these bytes, neither the loader nor the program. -/
def Context.fixed (c : Context) (a n flags : Nat) : Bool :=
  (c.still a n flags).isSome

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

/-- Where a mispredicted return waits. -/
private def pause := [0xf3,0x90,0x0f,0xae,0xe8,0xeb,0xf9]

/-- Code that puts r11 in place of its return address, and returns there. -/
private def swap := [0x4c,0x89,0x1c,0x24,0xc3]

/-- An entry of `-z retpolineplt` loads the address from its word into r11, and goes there by a return. The call before
that is in the entry itself if the entry can also bind the function, or else in code that all entries share. -/
private def Context.retpoline (c : Context) (a : Nat) : Option Nat := do
  guard (c.starts a [0x4c,0x8b,0x1d])
  let shared ← c.rip (a+8)
  if c.starts (a+7) [0xe9] then
    guard (c.fixed a 12 5 && c.fixed shared 21 5 && c.starts shared ([0xe8,11,0,0,0] ++ pause) && c.starts (shared+16) swap)
  else
    let wait ← c.rip (a+13)
    guard (c.starts (a+7) [0xe8] && c.starts (a+12) [0xe9] && c.fixed a 17 5)
    guard (c.fixed shared 5 5 && c.starts shared swap && c.fixed wait 7 5 && c.starts wait pause)
  c.rip (a+3)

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
private def Context.covered (c : Context) (a : Nat) (cold : Bool) (either : Bool := false) : Result (Option Nat) := do
  let wrong := s!"incorrect unwind information for a PLT entry at 0x{String.ofList (Nat.toDigits 16 a)}"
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
    require ((own == pltProgram (c.starts a endbr) || either && own == pltProgram false) && row.1 % 16 == 0 && (a-row.1)%16 == 0 && row.1 < a) wrong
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
  -- With `-z retpolineplt`, the way to the loader is an entry too.
  guard (c.rip (start+2) == some (table+8) && (c.jump (start+6) == some (table+16) ||
    c.starts (start+13) [0xe8] && c.starts (start+18) pause && c.fixed start 25 5 && c.starts (start+6) [0x4c,0x8b,0x1d] &&
      c.rip (start+9) == some (table+16) && (c.rip (start+14)).any fun a => c.starts a swap && c.fixed a 5 5))
  let row := (← c.v.tags.lookup 23)+24*index
  guard (24*index+24 ≤ (← c.v.tags.lookup 2))
  -- The slot leads past the jump of an entry, or to a separate entry.
  let frame ← (c.covered (if first == cold then first-6 else first) true).toOption
  guard (frame.all (· == start))
  return number c.b (← c.near row 8) 8 == site).getD false

/-- The word that a PLT entry jumps through. Only an indirect jump, which needs the
address, has to land on ENDBR64. -/
def Context.entry (c : Context) (a : Nat) (taken : Bool) : Result Nat := do
  require (c.fixed a 6 5) "unmapped or writable code"
  if taken && c.features.val &&& 1 == 1 then require (c.starts a endbr) "missing ENDBR64 on PLT entry"
  -- GNU ld ignores this option.
  let o := c.x.plan.options
  let direct := if o.retpoline && o.lazy then none else c.jump (c.skip a)
  let some site := direct.or (if o.retpoline then c.retpoline a else none) | throw "invalid PLT entry"
  let _ ← c.covered a false
  if let some e := c.v.sites[site]? then
    if c.v.machine.request e.code == some .jump then
      -- Eager binding never uses the first value.
      require (eager c.v || c.lazy site) "PLT resolver path differs"
  return site

/-- Older versions of glibc fill in descriptors on their first use, by way of
code that passes on the second word of the GOT and jumps through a word of its own. -/
def Context.trampoline (c : Context) : Result Unit := do
  let wrong := "invalid code for lazy TLS descriptors"
  let (some a,some word) := (c.v.tags.lookup 0x6ffffef6,c.v.tags.lookup 0x6ffffef7) | do
    require (c.v.tags.lookup 0x6ffffef6 == none && c.v.tags.lookup 0x6ffffef7 == none) wrong
    return
  let start := c.skip a
  require (c.fixed a (start-a+12) 5 && c.starts start [0xff,0x35] && (c.jump (start+6)).isSome) wrong
  require (c.rip (start+2) == (c.v.tags.lookup 3).map (·+8) && c.jump (start+6) == some word) wrong
  require (word % 8 == 0 && c.v.allows 6 word 8) wrong
  -- GNU ld can use the rule for entries without ENDBR64, which is wrong
  -- just before the jump.
  let _ ← c.covered a true true

/-! ## Following references -/

/-- What one reference tells us. -/
inductive Step (c : Context) where
  /-- The start of an input section. -/
  | section_ (atom base : Nat)
  /-- A place in code, where a relay could be instead. -/
  | entry (e : Entry c.v c.b (writes c.v c.b))
  | bound (r : Reference c.x c.v c.b)
  /-- The address of a name that the linker defines. -/
  | edge (name : String) (address : Nat)
  | settled

/-- How an error starts if there is no rule for something. The file can be right. -/
def noRule := "unsupported "

/-- Name the place of an error, and keep `noRule` in front. -/
private def within (place : Unit → String) (r : Result α) : Result α :=
  r.mapError fun e => match e.dropPrefix? noRule with
    | some what => s!"{noRule}{what} in {place ()}"
    | none => s!"{place ()}: {e}"

private def describe (c : Context) (k : Key) : String := s!"`{c.x.plan.label k}'"

private def mergeable (d : Contribution) : Bool := d.flags &&& 0x10 != 0

/-- The size of the string at `first`, with its end. Its characters have `step` bytes. This only
looks as far as the string goes, as there can be thousands of references to a big section. -/
private def stringSize (data : ByteArray) (first step : Nat) : Option Nat := Id.run do
  for i in [0:(data.size-first)/step] do
    if (List.range step).all fun j => data[first+i*step+j]? == some 0 then return some (step*(i+1))
  return none

/-- Linkers join equal strings and constants, so compare the contents. -/
private def Context.same (c : Context) (d : Contribution) (off a : Nat) : Bool := (do
  let step := max d.stride 1
  let first := off/step*step
  let a := a-(off-first)
  let size ← if d.flags &&& 0x20 == 0 then some step else stringSize d.data first step
  let p ← c.near a size
  guard (c.fixed a size 4)
  return (c.b.extract p (p+size)).data == (d.data.extract first (first+size)).data).getD false

/-- The function that the loader calls to fill in this word. -/
private def Context.resolver (c : Context) (site : Nat) : Option Nat := do
  let e ← c.v.sites[site]?
  if c.v.machine.request e.code == some .indirect then some e.addend else none

/-- An indirect function of this file is known by the PLT entry that calls it. With an option such as `-Bsymbolic`, GNU ld leaves
one that others see to the loader in some places and binds it to the file in others. -/
private def Context.indirect (c : Context) (k : Key) : Bool :=
  c.x.plan.kind k == 10 && (!c.x.plan.dynamic k || !(c.x.plan.options.symbolic matches .none))

private def Context.enter (c : Context) (atom off a : Nat) (taken : Bool) : Step c :=
  let relay := (relayAt c.b c.still a).bind fun r => if h : r.start = a then some ⟨r,h⟩ else none
  .entry {atom, off, at_ := a, relay, taken}

private def Context.shared (c : Context) : Bool := c.x.plan.options.kind == .shared

/-- What the loader finds for this word is right. If the link has already chosen a
definition, that must be the first one that the loader sees, or a protected one, which it takes in any case. -/
private def Context.finds (c : Context) (k : Key) (site : Nat) : Bool :=
  let first := !c.shared || (c.v.tags.lookup 16).isSome || (c.v.tags.lookup 30).getD 0 &&& 2 != 0
  c.x.plan.dynamic k || match c.v.sites[site]? with
    | some e => (c.v.symbol c.b e.row).any (·.defined) && (first || (c.v.attributes c.b e.row).any (·.2.1 % 4 == 3))
    | none => false

/-- `a` is where a direct reference to the symbol leads, less the addend. If it is
only for a call, the program does not see the address. -/
def Context.direct (c : Context) (k : Key) (a : Nat) (addend : Int) (taken : Bool := true) : Result (Step c) := do
  let p := c.x.plan
  let differs := fun (_ : Unit) => s!"reference to {describe c k} differs"
  let published := fun (_ : Unit) => (c.rows.getD (c.x.wantedSymbol k).name []).any fun i =>
    (c.v.symbol c.b i).any fun s => s.value == a && a != 0 && s.version == (c.x.wantedSymbol k).version
  match p.place k with
  | .inside f n off =>
    require (!p.dynamic k) s!"{describe c k} is bound to this file"
    let some i := c.atoms[(f,n)]? | throw s!"{describe c k} is in a discarded section"
    let d := p.atoms[i]!.data
    if mergeable d then
      -- A named constant is the one at the symbol. Only for a section symbol
      -- does the addend choose. It is negative if an operand comes before
      -- the end of its instruction.
      let addend := if p.kind k == 3 then max 0 addend else 0
      let at_ := (off+addend).toNat
      let to := (((a : Int)+addend) % 2^64).toNat
      -- A loop over a constant can also refer to its end.
      require (at_ < d.size && c.same d at_ to || at_ == d.size && 0 < at_ && 0 < to && c.same d (at_-1) (to-1)) (differs ())
      return .settled
    if c.indirect k then
      let site ← c.entry a taken
      if let some start := c.resolver site then return c.enter i off start false
      if h : c.finds k site ∧ Bound c.x c.v c.b .address k 0 site then return .bound ⟨a,.address,k,0,site,h.2⟩
      throw (differs ())
    let (to,place) := (((a : Int)+addend) % 2^64,(off : Int)+addend)
    if (origin c.x i).code && 0 ≤ place && place < d.size then return c.enter i place.toNat to.toNat taken
    require (off ≤ a) (differs ())
    return .section_ i (a-off)
  | .shared l i =>
    require (published ()) (differs ())
    let lib := p.link.source.libraries[l]!
    let s := lib.symbols[i]!
    if p.function k then
      -- The PLT entry stands for the function in every module.
      let site ← c.entry a taken
      if h : Bound c.x c.v c.b .address k 0 site then return .bound ⟨a,.address,k,0,site,h⟩
      throw (differs ())
    -- The loader copies the variable here, perhaps by another of its names.
    let some e := c.v.sites[a]? | throw s!"missing copy of {describe c k}"
    let some copied := c.v.symbol c.b e.row | throw (differs ())
    -- LLD can ask by a short name of a longer variable, which loses the rest.
    let (room,_) := p.link.source.replaces l s.value
    let kept := room != 0 && c.v.written c.b e == room
    let rest := !kept && c.x.tables.rows.any fun r => match r.source with
      | .copy n => p.copies[n]!.library == l && p.copies[n]!.value == s.value && r.size > c.v.written c.b e
      | _ => false
    require (!rest) s!"incomplete copy of {describe c k}"
    require (c.v.machine.request e.code == some .copy && copied.value == a && c.v.allows 6 a (c.v.written c.b e) &&
      lib.symbols.any fun t => t.defined && t.value == s.value && letters t.name == copied.name && (t.size == c.v.written c.b e || kept) &&
        copied.version == t.version.map fun v => (letters lib.soname,letters v))
      s!"invalid copy of {describe c k}"
    let constant := lib.readonly.any fun (first,stop) => first ≤ s.value && s.value < stop
    require (if constant then !hardened c.x c.v || shields c.v a (c.v.written c.b e) else open_ c.v a (c.v.written c.b e))
      s!"different protection of the copy of {describe c k}"
    return .settled
  | .absolute n => require (a == n) (differs ()); return .settled
  -- A missing optional symbol is a null pointer, unless the loader may find it.
  | .missing => require (a == 0 || p.dynamic k && !p.options.static) (differs ()); return .settled
  | .layout _ => return .edge (p.label k) a

/-- The word at `site` holds the address of the symbol after loading. -/
def Context.word (c : Context) (field site : Nat) (k : Key) (addend : Int) : Result (Step c) := do
  if h : c.finds k site ∧ Bound c.x c.v c.b .address k addend site then return .bound ⟨field,.address,k,addend,site,h.2⟩
  let less := fun (n : Nat) => (((n : Int)-addend) % 2^64).toNat
  if c.indirect k && addend == 0 then
    if let some start := c.resolver site then
      let .inside f n off := c.x.plan.place k | throw s!"reference to {describe c k} differs"
      let some i := c.atoms[(f,n)]? | throw s!"{describe c k} is in a discarded section"
      return c.enter i off start false
  match c.v.word c.b site with
  | some (.moved n) =>
    -- The start of the file is not a null pointer.
    require (!(c.x.plan.place k matches .missing)) s!"reference to {describe c k} differs"
    c.direct k (less n) addend
  | some (.fixed n) =>
    match c.x.plan.place k with
    | .missing =>
      -- Another module may define it later, unless the program decides here. Then it doesn't ask the loader for the name elsewhere, either.
      require (less n == 0 && (!c.x.plan.dynamic k || !c.shared && (c.rows.getD (c.x.wantedSymbol k).name []).isEmpty))
        s!"reference to {describe c k} differs"
      return .settled
    | .absolute _ => c.direct k (less n) addend
    | .layout _ =>
      -- In a static PIE this table is empty, and needs no address.
      if c.v.kind != 2 && less n == 0 && ["__rela_iplt_start","__rela_iplt_end"].contains (c.x.plan.label k) then
        return .edge (c.x.plan.label k) 0
      require (c.v.kind == 2) s!"missing relocation for {describe c k}"
      c.direct k (less n) addend
    | _ =>
      require (c.v.kind == 2) s!"missing relocation for {describe c k}"
      c.direct k (less n) addend
  | _ => throw s!"GOT or PLT reference to {describe c k} differs"

/-- A branch goes to the function itself or to a PLT entry. It leads to `a` plus the addend. -/
def Context.branch (c : Context) (field a : Nat) (k : Key) (addend : Int := 0) : Result (Step c) := do
  match c.x.plan.place k with
  | .inside .. => if !c.x.plan.dynamic k then return ← c.direct k a addend false
  | .missing =>
    -- Nothing asks the loader for the name, so the address is null everywhere, and the program does not take this branch.
    if !c.x.plan.dynamic k || a == 0 && (c.rows.getD (c.x.wantedSymbol k).name []).isEmpty then return .settled
  | .absolute _ | .layout _ => return ← c.direct k a 0
  | .shared .. =>
    -- Code can also go to a variable of a library, which is where its copy is.
    if !c.x.plan.function k && addend == 0 && (c.v.sites[a]?).any (c.v.machine.request ·.code == some .copy) then return ← c.direct k a 0 false
  match ← c.word field (← c.entry a false) k 0 with
  | .entry e => return .entry {e with taken := false}
  | s => return s

private def displacement (b : ByteArray) (p width : Nat) : Int :=
  let n := number b p width
  if n < 2^(8*width-1) then n else (n : Int)-2^(8*width)

/-- Code that counts from the start of the GOT finds it first with a relocation
of the same section. `note` checks that all agree on the place. -/
private def Context.anchor (c : Context) (base : Nat) (d : Contribution) : Result Nat :=
  let near := d.relocs.findSome? fun r => do
    let rule ← c.x.machine.rule r.code
    guard (rule.value == .tableRelative)
    let p ← c.near (base+r.offset) rule.width
    return (((base+r.offset : Nat) : Int)+displacement c.b p rule.width-r.addend) % 2^64 |>.toNat
  match near.or (c.v.tags.lookup 3) with
  | some a => .ok a
  | none => .error "unsupported reference to an unknown GOT"

/-- The bytes of a section that a relocation at address `a` may change, as an
offset and size, and what the field refers to. -/
def Context.field (c : Context) (a file : Nat) (d : Contribution) (r : Reloc) (rule : Rule) :
    Result ((Nat × Nat) × Step c) := do
  let k := c.x.plan.link.key file r.symbol
  let own := (r.offset,rule.width)
  let some p := c.near a rule.width | throw "relocated field is not in the file"
  let relative := fun (_ : Unit) => (((a : Int)+displacement c.b p rule.width-r.addend) % 2^64).toNat
  match rule.value with
  | .address =>
    if rule.width == 8 then return (own,← c.word a a k r.addend)
    let step := fun (n : Int) => c.direct k ((n-r.addend) % 2^64).toNat r.addend
    let signed := displacement c.b p rule.width
    if rule.fit == .signed then return (own,← step signed)
    match step (number c.b p rule.width) with
    | .ok s => return (own,s)
    | .error e => if rule.fit == .either then return (own,← step signed) else throw e
  | .relative =>
    let s := relative ()
    -- Assemblers also use this form for calls.
    let call := r.offset != 0 && d.flags &&& 4 != 0 && [0xe8,0xe9].contains (bytes d.data (r.offset-1)) && r.addend == -4
    if call then return (own,← c.branch a s k)
    -- In a table for `switch`, the addend also has the distance from the start of the table.
    -- The sum can be the start of another function by chance, so it is not an address of it.
    if d.flags &&& 4 == 0 then return (own,← c.direct k s r.addend (c.x.plan.kind k != 3))
    -- The field ends an instruction that addresses the symbol plus this much.
    return (own,← c.direct k s (r.addend+4))
  | .branch => return (own,← c.branch a (relative ()) k (r.addend+4))
  | .slotRelative .address =>
    let old := fun i => bytes d.data (r.offset-i)
    let new := fun i => bytes c.b (p-i)
    let register := old 1/8%8
    let load := old 1 % 64/8*8+5 == old 1
    if r.offset ≥ 2 && [9,41,42,43].contains r.code && r.addend == -4 then
      if old 2 == 0x8b && load && new 2 == 0x8d && new 1 == old 1 then
        -- In a file that can be anywhere, no distance leads to a null pointer.
        require (c.v.kind == 2 || !(c.x.plan.place k matches .missing)) s!"reference to {describe c k} differs"
        return ((r.offset-2,6),← c.direct k (relative ()) 0)
      if old 2 == 0xff && old 1 == 0x15 && new 2 == 0x67 && new 1 == 0xe8 then
        return ((r.offset-2,6),← c.branch a (relative ()) k)
      if old 2 == 0xff && old 1 == 0x25 && new 2 == 0xe9 && bytes c.b (p+3) == 0x90 then
        return ((r.offset-2,6),← c.branch a (((a : Int)+3+displacement c.b (p-1) 4) % 2^64).toNat k)
      -- The address as an operand. The register moves to another field, and
      -- so do its top bits in the prefix.
      let operand := match old 2 with
        | 0x8b => some (0xc7,0xc0+register)
        | 0x85 => some (0xf7,0xc0+register)
        | op => if op % 8 == 3 && op < 0x40 then some (0x81,0xc0+op+register-3) else none
      if operand == some (new 2,new 1) && load && r.code != 9 then
        -- An operation on 32 bits doesn't extend the sign of the operand.
        let long := r.code != 41 && old 3/8%2 == 1
        let extended := c.direct k (displacement c.b p 4 % 2^64).toNat 0
        let target ← if long then extended else match c.direct k (number c.b p 4) 0 with
          | .ok s => pure s
          | .error _ => extended
        if r.code == 41 then return ((r.offset-2,6),target)
        let prefix_ := if r.code == 42 then old 3/8*8+old 3/4%2 else old 3/8%2*8+old 3/64%2*16+old 3/4%2
        require (r.offset ≥ 3 && new 3 == prefix_) s!"changed instruction for {describe c k}"
        return ((r.offset-3,7),target)
    return (own,← c.word a (relative ()) k 0)
  | .tableRelative => return (own,.edge "_GLOBAL_OFFSET_TABLE_" (relative ()))
  | .fromTable | .branchFromTable | .slotOffset .address =>
    let start ← c.anchor (a-r.offset) d
    let s := (((start : Int)+displacement c.b p rule.width-r.addend) % 2^64).toNat
    match rule.value with
    | .fromTable => return (own,← c.direct k s r.addend)
    | .branchFromTable => return (own,← c.branch a s k r.addend)
    | _ => return (own,← c.word a s k 0)
  | .size =>
    if let some e := c.v.sites[a]? then
      -- The loader can fill in the size of what it finds, so it has to look for the same name.
      let want := c.x.wantedSymbol k
      require (c.x.plan.dynamic k && e.code == r.code && e.row != 0 && e.addend == (r.addend % 2^64).toNat &&
        c.v.written c.b e == rule.width && c.v.allows 2 a rule.width && (c.v.symbol c.b e.row).any fun s =>
        s.name == want.name && s.version == want.version && s.defined == (c.v.sites[s.value]?).any (·.row == e.row) &&
        (c.v.attributes c.b e.row).any fun (info,other,size) =>
          [1,2].contains (info/16) && other%4 == 0 &&
          (!s.defined || size == c.x.size k && (c.v.sites[s.value]?).any (·.code == 5))) s!"size of {describe c k} differs"
      return (own,.settled)
    require ((beside c.writes a rule.width).all fun (site,n) => site+n ≤ a || a+rule.width ≤ site)
      "the loader changes a static size"
    require ((number c.b p rule.width : Int) == (c.x.size k+r.addend) % 2^(8*rule.width)) s!"size of {describe c k} differs"
    return (own,.settled)
  | _ => throw s!"unsupported relocation type {r.code}"

private def need (p : Prop) [Decidable p] (what : String) : Result (PLift p) := CoreLink.need p what

/-! ## Thread-local accesses

A linker can keep the instructions of an access, or replace them by ones that
need less work in the loader. An access is compared by the address that it computes. As
addresses of this block we use those of the template. -/

open LinkReference.TlsLower (Form gdForm ldForm subForm ieForm descForm apxForm evexForm loadTP)

private structure Access (c : Context) where
  first : Nat
  count : Nat
  steps : Array (Step c) := #[]
  /-- The address that offsets in the block count from after this access. -/
  module : Option Nat := none
  /-- The call of the next relocation has been replaced too. -/
  pair : Bool := false
  /-- Whether a descriptor is still there, for its call. -/
  descriptor : Option Bool := none

private def Context.block (c : Context) : Result (Nat × Nat) := do
  let some t := c.v.template | throw "missing TLS segment"
  require (t.2.2.2 != 0 && t.1 % t.2.2.2 == 0) "misaligned TLS segment"
  return (t.1,c.x.machine.threadPointer t.1 t.2.2.1 t.2.2.2)

private def moduleBase := "_TLS_MODULE_BASE_"

/-- The symbol plus addend has this address in the block. -/
private def Context.own (c : Context) (k : Key) (a addend : Int) : Result (Step c) := do
  -- An optional variable that is missing has no address, and linkers choose any.
  if c.x.plan.place k matches .missing then return .settled
  let .inside .. := c.x.plan.place k | throw s!"thread-local reference to {describe c k} differs"
  c.direct k ((a-addend) % 2^64).toNat addend

/-- The address for a word with an offset from the thread pointer. -/
private def Context.threadWord (c : Context) (k : Key) (site : Nat) : Result Int := do
  let (start,tp) ← c.block
  match c.v.word c.b site with
  | some (.thread 0 a) => return start+a
  | some (.fixed a) =>
    require (!c.shared) s!"missing relocation for {describe c k}"
    return ((tp+a) % 2^64 : Nat)
  | _ => throw s!"thread-local reference to {describe c k} differs"

private def Context.thread (c : Context) (field site : Nat) (k : Key) (addend : Int) : Result (Step c) := do
  if h : c.finds k site ∧ Bound c.x c.v c.b .thread k addend site then return .bound ⟨field,.thread,k,addend,site,h.2⟩
  c.own k (← c.threadWord k site) addend

/-- Word one is the module, and word two the offset in its block. -/
private def Context.general (c : Context) (field site : Nat) (k : Key) : Result (Array (Step c)) := do
  if h : c.finds k site ∧ Bound c.x c.v c.b .module k 0 site then
    if g : Bound c.x c.v c.b .block k 0 (site+8) then
      return #[.bound ⟨field,.module,k,0,site,h.2⟩,.bound ⟨field,.block,k,0,site+8,g⟩]
  let (start,_) ← c.block
  match c.v.word c.b site, c.v.word c.b (site+8) with
  | some m, some (.fixed a) =>
    require (m == .module 0 || !c.shared && m == .fixed 1) s!"thread-local reference to {describe c k} differs"
    return #[← c.own k (start+a) 0]
  | _, _ => throw s!"thread-local reference to {describe c k} differs"

/-- Read one access in the section at `base`. -/
private def Context.access (c : Context) (base file : Nat) (d : Contribution) (r : Reloc) (next : Option Reloc)
    (module : Option Nat) : Result (Access c) := do
  let k := c.x.plan.link.key file r.symbol
  -- A file without its own variables can still use those of others.
  let (start,tp) ← if c.v.template.isNone then pure (0,0) else c.block
  let some p := c.near base d.size | throw "section is not in the file"
  let old := fun q n => if q+n ≤ d.size then (List.range n).map fun i => bytes d.data (q+i) else []
  let new := fun q n => if q+n ≤ d.size then (List.range n).map fun i => bytes c.b (p+q+i) else []
  let before := fun n => if n ≤ r.offset then old (r.offset-n) n else []
  let field := base+r.offset
  let far := fun q => ((base+q+4 : Nat)+displacement c.b (p+q) 4) % 2^64 |>.toNat
  let differs := fun (_ : Unit) => s!"thread-local reference to {describe c k} differs"
  -- The value in the immediate of a replacement, if the rest is there.
  let value := fun (f : Form) =>
    let at_ := r.offset-f.back
    let code := new at_ f.code.length
    match f.imm with
    | none => if code == f.code then some 0 else none
    | some i => if code.take i == f.code.take i && code.drop (i+4) == f.code.drop (i+4) && code.length == f.code.length then
        some (displacement c.b (p+at_+i) 4) else none
  let kept := fun n => new (r.offset-n) n == before n
  let called := fun (delta : Nat) (codes : List Nat) => next.any fun y =>
    y.offset == r.offset+delta && codes.contains y.code && c.x.plan.label (c.x.plan.link.key file y.symbol) == "__tls_get_addr"
  let single := fun (form : Option Form) => do
    let some f := form | throw "unsupported thread-local instruction"
    let some t := value f | throw (differs ())
    return (r.offset-f.back,f.code.length,(tp : Int)+t)
  let rest := r.addend+4
  match r.code with
  | 19 =>
    if kept 3 then return {first := r.offset, count := 4, steps := ← c.general field (far r.offset) k}
    let after := old (r.offset+4) (min 15 (d.size-(r.offset+4)))
    let some (f,callee) := (gdForm (before 4) after).or (gdForm (before 3) after) | throw "unsupported thread-local instruction"
    require (called callee.delta callee.codes) "unsupported thread-local call"
    let out : Access c := {first := r.offset-f.back, count := f.code.length, pair := true}
    if let some t := value f then return {out with steps := #[← c.own k ((tp : Int)+t) 0]}
    -- Add the word in the GOT to the thread pointer.
    let add := {f with code := loadTP ++ [0x48,0x03,0x05,0,0,0,0] ++ f.code.drop 16}
    let some _ := value add | throw (differs ())
    return {out with steps := #[← c.thread field (far (r.offset-f.back+12)) k 0]}
  | 20 =>
    if kept 3 then
      let site := far r.offset
      let some m := c.v.word c.b site | throw (differs ())
      require ((m == .module 0 || !c.shared && m == .fixed 1) && c.v.word c.b (site+8) == some (.fixed 0)) (differs ())
      return {first := r.offset, count := 4, module := some start}
    let after := old (r.offset+4) (min 15 (d.size-(r.offset+4)))
    for (form,at_) in [(ldForm (before 3) after,tp),(subForm 0 (before 3) after,tp),(subForm (tp-start) (before 3) after,start)] do
      let some (f,callee) := form | continue
      if (value f).isNone then continue
      require (called callee.delta callee.codes && !c.shared) "unsupported thread-local call"
      return {first := r.offset-f.back, count := f.code.length, module := some at_, pair := true}
    throw (differs ())
  | 22 | 44 | 50 =>
    let (n,form) := match r.code with
      | 22 => (3,ieForm (before 3))
      | 44 => (4,apxForm 0x8b (before 4))
      | _ => (6,evexForm (before 6))
    if kept n then return {first := r.offset, count := 4, steps := #[← c.thread field (far r.offset) k rest]}
    let (first,count,a) ← single form
    return {first, count, steps := #[← c.own k a rest]}
  | 34 | 45 =>
    let (n,form) := if r.code == 34 then (3,descForm (before 3)) else (4,apxForm 0x8d (before 4))
    let base_ := c.x.plan.label k == moduleBase
    if kept n then
      let site := far r.offset
      let out : Access c := {first := r.offset, count := 4, descriptor := some true}
      if h : c.finds k site ∧ Bound c.x c.v c.b .descriptor k rest site then
        return {out with steps := #[.bound ⟨field,.descriptor,k,rest,site,h.2⟩]}
      let some e := c.v.sites[site]? | throw (differs ())
      require (c.v.machine.request e.code == some .descriptor && e.row == 0) (differs ())
      if base_ then return {out with module := some (start+e.addend)}
      return {out with steps := #[← c.own k (start+e.addend) rest]}
    -- A load of the offset has the same operands.
    if before n == (new (r.offset-n) n).set (n-2) 0x8d && bytes c.b (p+r.offset-2) == 0x8b then
      let out : Access c := {first := r.offset-n, count := n+4, descriptor := some false}
      if base_ then return {out with module := some ((← c.threadWord k (far r.offset)) % 2^64).toNat}
      return {out with steps := #[← c.thread field (far r.offset) k rest]}
    let (first,count,a) ← single form
    let out : Access c := {first, count, descriptor := some false}
    if base_ then return {out with module := some (a % 2^64).toNat}
    return {out with steps := #[← c.own k a rest]}
  | 35 =>
    let is := new r.offset 2
    if is == [0xff,0x10] then return {first := r.offset, count := 0, descriptor := some true}
    require (old r.offset 2 == [0xff,0x10] && is == [0x66,0x90]) "changed descriptor call"
    return {first := r.offset, count := 2, descriptor := some false}
  | 17 | 21 =>
    let width := if r.code == 17 then 8 else 4
    -- Data has offsets from the start of the block.
    let from_ := if d.code then module.getD (if c.shared then start else tp) else start
    return {first := r.offset, count := width
            steps := #[← c.own k ((from_ : Int)+displacement c.b (p+r.offset) width) r.addend]}
  | 18 | 23 =>
    let width := if r.code == 18 then 8 else 4
    if width == 8 then return {first := r.offset, count := 8, steps := #[← c.thread field field k r.addend]}
    return {first := r.offset, count := 4, steps := #[← c.own k ((tp : Int)+displacement c.b (p+r.offset) 4) r.addend]}
  | n => throw s!"unsupported relocation type {n}"

/-- Relocations of thread-local accesses. -/
private def threadCode (n : Nat) : Bool := [17,18,19,20,21,22,23,34,35,44,45,47,48,50,51].contains n

/-- Compare one input section with the file, and list what it refers to. -/
def Context.atom (c : Context) (i base : Nat) : Result (Array (Step c) × Contents c.x c.v c.b) := do
  let a := c.x.plan.atoms[i]!
  let d := origin c.x i
  let named := fun (_ : Unit) => s!"{(c.x.plan.link.source.files[a.file]!).path}:({a.data.name})"
  within named do
    let mut steps := #[]
    let mut loose : Array (Loose (origin c.x i)) := #[]
    let mut module : Option Nat := none
    let mut calls : HashMap Key Bool := {}
    let relocs := (origin c.x i).relocs
    -- Offsets in the block can come before the access that finds the block.
    for n in [:relocs.size] do
      let r := relocs[n]!
      if r.code == 20 || [34,45].contains r.code && c.x.plan.label (c.x.plan.link.key a.file r.symbol) == moduleBase then
        let found := (← c.access base a.file d r relocs[n+1]? none).module
        require (module.isNone || module == found) "different places for the thread-local block"
        module := found
    if module.isNone && !c.shared then
      module := standaloneBlock c.v c.b c.x.plan.link base a.file d
    let mut gone := false
    for h : n in [:relocs.size] do
      let r := relocs[n]
      if gone then
        gone := false
        continue
      if c.x.machine.marker r.code && r.code != 35 then continue
      let listed : r ∈ (origin c.x i).relocs := Array.getElem_mem h.upper
      if threadCode r.code then
        let t ← c.access base a.file d r relocs[n+1]? module
        let near ← need _ "unsupported field"
        loose := loose.push ⟨r,listed,t.first,t.count,near.down⟩
        steps := steps ++ t.steps
        gone := t.pair
        if let some kept := t.descriptor then
          let k := c.x.plan.link.key a.file r.symbol
          require (calls.getD k kept == kept) "thread-local descriptor and call do not match"
          calls := calls.insert k kept
      else
        let some rule := c.x.machine.rule r.code | throw s!"unsupported relocation type {r.code}"
        let ((first,count),step) ← c.field (base+r.offset) a.file d r rule
        let near ← need _ "unsupported field"
        loose := loose.push ⟨r,listed,first,count,near.down⟩
        steps := steps.push step
    let aligned ← need _ "misaligned section"
    -- Decide one after another for a better message.
    if d.size != 0 && !d.zero then
      require ((c.v.offset c.b base d.size).isSome) "section is not in the file"
      require (c.v.allows (Contribution.needs d) base d.size && (d.writes || !d.code || !c.v.allows 2 base d.size))
        "unmapped or writable code"
    let what := if d.code then "changed caller instructions" else if d.zero then "missing zero-filled storage" else "changed contents"
    let copied ← need _ what
    let thread ← need _ "thread-local storage outside its segment"
    let kept : PLift (d.size = 0 ∨ (d.zero && d.tls) = true ∨ ∀ w ∈ beside c.writes base d.size,
      w.1+w.2 ≤ base ∨ base+d.size ≤ w.1 ∨ whole loose base w = true) ← need _ "the loader changes other bytes"
    have kept := kept.down.imp_right fun h => h.imp_right fun h => fun w hw => by
      rcases beside_spec c.ordered base d.size (c.all w hw) with near | before | after
      · exact h w near
      · exact .inl before
      · exact .inr (.inl after)
    return (steps,⟨i,base,loose,aligned.down,copied.down,thread.down,kept⟩)

/-- Compare a frame record with the one at an address, and follow its
pointers to code, exception tables and personality routines. -/
def Context.record (c : Context) (i : Nat) (record : Frames.Record) (first at_ : Nat) :
    Result (Array (Step c) × (loose : Array (Loose (origin c.x i))) ×'
      PLift (∃ p ∈ recordAt c.v c.b at_, SameRecord c.b (origin c.x i) record loose first p)) := do
  let some p := c.near at_ 8 | throw "frame record is not in the file"
  require (c.fixed at_ (4+number c.b p 4) 4) "unmapped or writable frame record"
  let mut steps := #[]
  let mut loose : Array (Loose (origin c.x i)) := #[]
  let relocs := (origin c.x i).relocs
  -- They are in order of address, or the section would have no records.
  let low := bisect (fun n => record.start ≤ relocs[n]!.offset) relocs.size 0 relocs.size
  for n in [low:low+record.relocs.size] do
    let ⟨r,h⟩ : {r // r ∈ relocs} ← match h : relocs[n]? with
      | some r => pure ⟨r,Array.mem_of_getElem? h⟩
      | none => throw "unsorted frame record"
    let some rule := c.x.machine.rule r.code | throw s!"unsupported relocation type {r.code}"
    let ((from_,count),step) ← c.field (at_+(r.offset-record.start)) c.x.plan.atoms[i]!.file (origin c.x i) r rule
    let near ← need _ "unsupported field"
    loose := loose.push ⟨r,h,from_,count,near.down⟩
    -- Only the unwinder sees these addresses.
    steps := steps.push (match step with | .entry e => .entry {e with taken := false} | s => s)
  let same ← need _ "different frame record"
  return (steps,⟨loose,same⟩)

/-- Where the instructions start in the header of frame records at `p`, counted from it.
`Frames.encoding` has read the header before. -/
private def rules (b : ByteArray) (p : Nat) : Nat :=
  let text := View.text b (p+9)
  let q := (Frames.leb b (p+10+text.length)).2
  let q := (Frames.leb b q).2
  let q := if bytes b (p+8) == 1 then q+1 else (Frames.leb b q).2
  if text.isEmpty then q-p else
    let (size,next) := Frames.leb b q
    next+size-p

/-- Compare the unwind information of an input section at `base`. -/
def Context.unwind (c : Context) (i base : Nat) : Result (Array (Step c) × Array (Frame c.x c.v c.b c.table)) := do
  let mut steps := #[]
  let mut out := #[]
  for (j,record,header) in c.frames.getD i [] do
    let a := c.x.plan.atoms[j]!
    let subject ← record.subject
    let .inside _ _ off := c.x.plan.place (c.x.plan.link.key a.file subject.symbol) | throw "frame without a function"
    let some cie := record.cie | continue
    let encoding ← Frames.encoding a.data.data cie
    let size ← Frames.extent a.data.data encoding (record.start+8)
    let first ← Frames.instructions a.data.data cie encoding record.start
    if size == 0 then continue
    let code := (((base+off : Nat) : Int)+subject.addend).toNat
    let (more,frame) ← within (fun _ => s!"unwind information at offset {code-base} of {(c.x.plan.link.source.files[a.file]!).path}:({c.x.plan.atoms[i]!.data.name})") do
      let hit : PLift (c.table.size ≠ 0 ∧ Unwind.lookup c.table code = (code,(Unwind.lookup c.table code).2)) ← need _ "missing frame"
      let next : PLift (alone c.table code size = true) ← need _ "another frame starts in the function"
      have alone := alone_spec c.sorted (by rw [hit.down.2]) next.down
      let at_ := (Unwind.lookup c.table code).2
      let (more,⟨loose,same⟩) ← c.record j record first at_
      let some p := c.near at_ 8 | throw "missing frame"
      -- Nothing has to follow the last record.
      let named := (c.near (at_+8) (number c.b p 4-4)).bind fun q => (Frames.address c.b encoding q (at_+8)).toOption
      require (named == some code) "the frame names other code"
      -- The header has the rules at the start of the function.
      let (rest,_) ← c.record j header (rules a.data.data header.start) (at_+4-number c.b (p+4) 4)
      return (more ++ rest,(⟨j,record,loose,code,size,at_,c.sorted,hit.down,alone,first,same.down⟩ : Frame c.x c.v c.b c.table))
    steps := steps ++ more
    out := out.push frame
  return (steps,out)

/-- Whether the section seems to have its bytes around `off` if it starts at `base`. -/
private def Context.resembles (c : Context) (i base off : Nat) : Bool :=
  let d := origin c.x i
  let first := off-32
  let stop := min d.size (off+64)
  let near := d.relocs.filter fun r => first < r.offset+32 && r.offset < stop+16
  (c.near (base+first) (stop-first)).any fun p => (List.range (stop-first)).all fun n =>
    near.any (fun r => r.offset < first+n+16 && first+n < r.offset+32) || bytes c.b (p+n) == bytes d.data (first+n)

/-- Whether a frame of the inputs describes the function here. -/
private def Context.framed (c : Context) (i off : Nat) : Bool :=
  (c.frames.getD i []).any fun (j,record,_) => ((do
    let subject ← record.subject
    let .inside _ _ start := c.x.plan.place (c.x.plan.link.key c.x.plan.atoms[j]!.file subject.symbol) | return false
    return (start : Int)+subject.addend == off : Result Bool).toOption).getD false

/-- An unchanged file's copy of an inline function gives way when an earlier file gets one. Its old
frame can stay where the jump is. That is right if it starts there too, the caller's frame is
above the return address, and the first change comes after the start of the jump, which is `n` bytes on. -/
private def Context.outlived (c : Context) (a n : Nat) : Bool := (do
  guard (!c.table.isEmpty)
  let row := Unwind.lookup c.table a
  guard (row.1 == a && c.rip (row.2+8) == some (a+4))
  let p ← c.v.offset c.b row.2 16
  let length := number c.b p 4
  let header := row.2+4-number c.b (p+4) 4
  let q ← c.v.offset c.b header 24
  let size := number c.b q 4
  guard (c.fixed row.2 (4+length) 4 && c.fixed header (4+size) 4)
  let program := fun p first stop => (List.range (stop-first)).map fun i => bytes c.b (p+first+i)
  guard (((program q (rules c.b q) (4+size)).reverse.dropWhile (· == 0)).reverse == [0x0c,7,8,0x90,1])
  let first := if bytes c.b (q+9) == 0x7a then let (size,next) := Frames.leb c.b (p+16); next+size-p else 16
  -- `DW_CFA_advance_loc` has the distance in its low bits.
  let op ← (program p first (4+length)).head?
  guard (op / 64 == 1 && n < op % 64)).isSome

/-- Where the section starts that a reference leads to, and whether the
reference goes through a relay. A function can also start with a jump of its own. -/
private def Context.home (c : Context) (known : Option Nat) (e : Entry c.v c.b (SystemLink.Compare.writes c.v c.b)) : Result (Nat × Bool) := do
  let differs := fun (_ : Unit) => s!"reference to a place outside ({c.x.plan.atoms[e.atom]!.data.name})"
  let some ⟨r,_⟩ := e.relay | do
    require (!e.forced && e.off ≤ e.at_) (differs ())
    return (e.at_-e.off,false)
  let d := origin c.x e.atom
  let here := if e.off ≤ e.at_ then some (e.at_-e.off) else none
  let there := if e.off ≤ r.body then some (r.body-e.off) else none
  let row := fun a => c.table.size != 0 && (Unwind.lookup c.table a).1 == a
  let relayed :=
    if e.forced || here.isNone then true
    else if known.isSome && (known == here || known == there) then known != here
    -- A table of distances can refer to any byte. No code starts in a field that the linker fills in.
    else if d.relocs.any fun r => r.offset ≤ e.off && e.off < r.offset+4 then false
    else if !jumps d e.off then true
    else if c.framed e.atom e.off && row e.at_ != row r.body then row r.body
    else !here.any (c.resembles e.atom · e.off)
  if !relayed then return (here.getD 0,false)
  let some base := there | throw (differs ())
  if e.taken && c.features.val &&& 1 == 1 then require r.guarded "missing ENDBR64 at the old address of a function"
  if !c.outlived r.start (r.size-5) then let _ ← c.covered r.start false
  return (base,true)

/-- NOPs of any length, as linkers and assemblers write them. -/
private def idle : Nat → List Nat → Bool
  | _, [] => true
  | 0, _ => false
  | fuel+1, code =>
    -- Prefixes for operand size and for the CS segment.
    match code.dropWhile fun n => n == 0x66 || n == 0x2e with
    | 0x90::rest => idle fuel rest
    | 0x0f::0x1f::0x00::rest | 0x0f::0x1f::0x40::0::rest | 0x0f::0x1f::0x44::0::0::rest
    | 0x0f::0x1f::0x80::0::0::0::0::rest | 0x0f::0x1f::0x84::0::0::0::0::0::rest => idle fuel rest
    | _ => false

/-- `.init` and `.fini` are functions made of pieces from several files. The parts of the
one that starts at `at_`. -/
private def Context.pieces (c : Context) (symbol : String) (s : OutputSection) (at_ : Nat) : Result (List (Nat × Nat)) := do
  -- It also runs through the space between two pieces. LLD puts traps there.
  for (q,next) in s.pieces.toList.zip (s.pieces.toList.drop 1) do
    let from_ := q.2+(origin c.x q.1).size
    let some p := c.near (at_+from_) (next.2-from_) | throw s!"different code in {symbol}"
    require (idle (next.2-from_) ((List.range (next.2-from_)).map fun n => bytes c.b (p+n))) s!"different code in {symbol}"
  return s.pieces.toList.map fun (i,off) => (i,at_+off)

/-- The pieces of a section that starts at `at_`. -/
private def Context.arranged (c : Context) (s : OutputSection) (at_ : Nat) : Array (Nat × Nat) :=
  (if c.ranks.isEmpty then s.pieces else rearranged c.x.plan c.ranks s).map fun (i,off) => (i,at_+off)

/-- The same for pieces that a name leads to. -/
private def Context.resorted (c : Context) (found : List (Nat × Nat)) : List (Nat × Nat) :=
  match found with
  | [] | [_] => found
  | (i,base)::_ => ((do
    guard !c.ranks.isEmpty
    let s ← gathered c.x (outputName (origin c.x i).name)
    let (_,off) ← s.pieces.find? (·.1 == i)
    guard (off ≤ base && s.pieces.size == found.length)
    return (c.arranged s (base-off)).toList) : Option _).getD found

/-- In a static program, no tag leads to all of a function with several pieces. -/
private def Context.joined (c : Context) (i base : Nat) : Result (List (Nat × Nat)) := do
  if c.startup.isNone || ![".init",".fini"].contains (origin c.x i).name then return [(i,base)]
  for s in c.x.layout.sections do
    if let some (_,off) := s.pieces.find? (·.1 == i) then
      require (off ≤ base) s!"different code in {s.name}"
      return ← c.pieces s.name s (base-off)
  return [(i,base)]

/-- Whether the pieces of a section have the order of the sections that they belong to, as SHF_LINK_ORDER asks. -/
private def linked (x : Image) (s : OutputSection) : Bool := s.pieces.size > 1 && s.pieces.any fun (i,_) => (origin x i).flags &&& 0x80 != 0

/-- Note what a reference tells us. The result has the sections that it leads to. -/
private def Context.note (c : Context) (r : Report c.x c.v c.b c.table) (s : Step c) :
    Result (Report c.x c.v c.b c.table × List (Nat × Nat)) := do
  match s with
  | .bound e => return ({r with references := r.references.push e},[])
  | .settled => return ({r with local_ := r.local_+1},[])
  | .section_ i base => return ({r with local_ := r.local_+1},← c.joined i base)
  | .edge name a =>
    let r := {r with local_ := r.local_+1}
    if let some known := r.edges[name]? then
      require (known == a) s!"two addresses for `{name}'"
      return (r,[])
    let sections := c.resorted (← edge c.x c.v name a c.startup.isSome)
    -- `tables` finds the order of these later.
    let later := sections.length > 1 && (tableStart name).any fun (part,_) => c.freedom.shuffles || (gathered c.x part).any (linked c.x)
    return ({r with edges := r.edges.insert name a},if later then [] else sections)
  | .entry e =>
    let (base,relayed) ← c.home r.sections[e.atom]? e
    let mut r := {r with local_ := r.local_+1}
    if e.taken then r := {r with taken := r.taken.push ((e.atom,e.off),e.at_)}
    if let (true,some ⟨relay,_⟩) := (relayed,e.relay) then
      if let some old := r.moved[(e.at_,e.atom)]? then
        require (old.off == e.off) "two functions at the same old address"
      else r := {r with moved := r.moved.insert (e.at_,e.atom) ⟨e.atom,e.off,relay,0⟩}
    return (r,← c.joined e.atom base)

private def Context.notes (c : Context) (r : Report c.x c.v c.b c.table) (steps : Array (Step c)) (next : List (Nat × Nat)) :
    Result (Report c.x c.v c.b c.table × List (Nat × Nat)) := do
  let mut r := r
  let mut next := next
  for s in steps do
    let (more,found) ← c.note r s
    r := more
    next := found ++ next
  return (r,next)

/-- A section that agrees, with its unwind records, and what they refer to. -/
private structure Met (c : Context) where
  contents : Contents c.x c.v c.b
  frames : Array (Frame c.x c.v c.b c.table)
  steps : Array (Step c)

private def Context.meet (c : Context) (at_ : Nat × Nat) : Result (Met c) := do
  let (steps,contents) ← c.atom at_.1 at_.2
  let (more,frames) ← c.unwind at_.1 at_.2
  return ⟨contents,frames,steps ++ more⟩

/-- Note the place of each section, and keep those that are new. -/
private def Context.place (c : Context) (sections : HashMap Nat Nat) (at_ : List (Nat × Nat)) :
    Result (HashMap Nat Nat × Array (Nat × Nat)) := do
  let mut sections := sections
  let mut fresh := #[]
  for (i,base) in at_ do
    match sections[i]? with
    | some old =>
      require (old == base) s!"two addresses for {(c.x.plan.link.source.files[c.x.plan.atoms[i]!.file]!).path}:({c.x.plan.atoms[i]!.data.name}), 0x{String.ofList (Nat.toDigits 16 old)} and 0x{String.ofList (Nat.toDigits 16 base)}"
    | none =>
      sections := sections.insert i base
      fresh := fresh.push (i,base)
  return (sections,fresh)

/-- Follow sections until there are no new ones. Each is compared once. Bound the number of
references kept at a time. Finish all the comparisons in a round before taking notes, so that
a section error still precedes an error from following a reference in the same round. -/
private def follow (c : Context) : Nat → List (Nat × Nat) → Report c.x c.v c.b c.table → Result (Report c.x c.v c.b c.table)
  | _, [], r => .ok r
  | 0, _, _ => .error "too many references"
  | fuel+1, next, r => do
    let (sections,fresh) ← c.place r.sections (next.take 8192)
    let mut r := {r with sections}
    let mut rest := next.drop 8192
    -- Tasks here would share the plan and output, making reference counts atomic.
    for m in ← fresh.mapM c.meet do
      r := {r with contents := r.contents.push m.contents, frames := r.frames ++ m.frames}
      let (more,found) ← c.notes r m.steps rest
      r := more
      rest := found
    follow c fuel rest r

/-- Find an order in which the pieces fill a table from `p` to `stop`. -/
private def Context.arrange (c : Context) (r : Report c.x c.v c.b c.table) (stop : Nat) :
    Nat → List Nat → Nat → Option (List (Nat × Nat))
  | _, [], p => if p == stop then some [] else none
  | 0, _, _ => none
  | fuel+1, left, p => left.findSome? fun i => do
    let d := origin c.x i
    let base := (p+d.align-1)/d.align*d.align
    guard (base+d.size ≤ stop && (r.sections[i]?).all (· == base) && (c.atom i base).toOption.isSome)
    return (i,base)::(← c.arrange r stop fuel (left.erase i) (base+d.size))

/-- For each piece of a table, the section that it belongs to. -/
private def Context.owners (c : Context) (s : OutputSection) : Result (List (Nat × Nat)) :=
  s.pieces.toList.mapM fun (i,_) => do
    let a := c.x.plan.atoms[i]!
    let some owner := c.atoms[(a.file,a.data.link)]? | throw s!"{noRule}order of ({s.name})"
    return (i,owner)

/-- The pieces of a table that starts at `start`, in the order of the sections that they belong to. Perhaps only the
table leads to some of those. Expect them after all that they follow in our link. `inOrder` has the last word. -/
private def Context.follows (c : Context) (r : Report c.x c.v c.b c.table) (s : OutputSection) (start : Nat) : Result (List (Nat × Nat)) := do
  let owners ← c.owners s
  let ours : HashMap Nat Nat := if owners.all fun (_,k) => r.sections.contains k then {} else
    c.x.layout.sections.foldl (init := {}) fun m s => s.pieces.foldl (init := m) fun m (i,off) => m.insert i (s.addr+off)
  let mut last := 0
  let mut keyed := []
  for (at_,i,owner) in (owners.map fun (i,k) => (ours.getD k 0,i,k)).mergeSort fun a b => decide (a.1 ≤ b.1) do
    let base := r.sections[owner]?
    last := max last (base.getD 0)
    keyed := ((base.getD last,at_),i)::keyed
  let order := (keyed.reverse.mergeSort fun a b => a.1.1 < b.1.1 || a.1.1 == b.1.1 && a.1.2 ≤ b.1.2).map (·.2)
  let spans := CoreLink.Layout.place 0 (order.map fun i => ((origin c.x i).size,(origin c.x i).align))
  return order.zipWith (fun i span => (i,start+span.1)) spans

/-- With all places known, each table has the order of the sections that its pieces belong to. -/
private def Context.inOrder (c : Context) (r : Report c.x c.v c.b c.table) : Result Unit := do
  for (name,_) in r.edges do
    let some (part,_) := tableStart name | continue
    let some s := (gathered c.x part).filter (linked c.x) | continue
    let places := (← c.owners s).filterMap fun (i,k) => do return (← r.sections[i]?,← r.sections[k]?)
    let places := places.mergeSort fun a b => decide (a.1 ≤ b.1)
    require ((places.zip (places.drop 1)).all fun (a,b) => a.1 == b.1 || a.2 ≤ b.2) s!"({s.name}) does not have the order of its functions"

/-- The places of the sections in each table whose order depends on others, or that a shuffled link has. -/
private def Context.tables (c : Context) (r : Report c.x c.v c.b c.table) : Result (List (Nat × Nat)) := do
  let mut out := []
  if !c.freedom.shuffles then
    for (name,a) in r.edges do
      let some (part,start) := tableStart name | continue
      let some s := (gathered c.x part).filter (linked c.x) | continue
      let start := if start then a else a-s.size
      out := (← c.follows r s start) ++ out
    return out
  for (name,start) in r.edges do
    let some (part,true) := tableStart name | continue
    let pieces := (← edge c.x c.v name start).map (·.1)
    if pieces.length < 2 then continue
    let some stop := r.edges["__stop_"++part]? | throw s!"cannot find the end of ({part})"
    let some found := c.arrange r stop pieces.length pieces start | throw s!"different sections in ({part})"
    out := found ++ out
  return out

/-- The loader calls each resolver that a relocation names, so it must be one of the inputs. Perhaps nothing else leads to
its section, so follow that too. -/
private def Context.resolvers (c : Context) (fuel : Nat) (r : Report c.x c.v c.b c.table) : Result (Report c.x c.v c.b c.table) := do
  let called := (c.v.entries.filter fun e => c.v.machine.request e.code == some .indirect).map (·.addend)
  if called.isEmpty then return r
  let link := c.x.plan.link
  let own := (List.range link.source.files.size).flatMap fun f =>
    (List.range link.source.files[f]!.symbols.size).filterMap fun j =>
      let k := link.key f j
      match c.x.plan.place k with
      | .inside f n off => if c.x.plan.kind k == 10 then (c.atoms[(f,n)]?).map (·,off) else none
      | _ => none
  called.foldlM (init := r) fun r a => do
    let known := own.any fun (i,off) => (r.sections[i]?).any fun base => base+off == a || (r.moved[(a,i)]?).any (·.off == off)
    if known then return r
    let some r := own.findSome? fun (i,off) =>
      if r.sections.contains i || a < off then none else (follow c fuel [(i,a-off)] r).toOption | throw "the loader calls an unknown resolver"
    return r

/-- Every module has to see the one copy of a library's variable, whichever of its names it uses. -/
private def Context.copies (c : Context) : Result Unit := do
  let link := c.x.plan.link
  let raw := fun i => (c.v.tags.lookup 6).bind fun t => c.v.offset c.b (t+24*i) 24
  for e in c.v.entries.filter fun e => c.v.machine.request e.code == some .copy do
    let some copied := c.v.symbol c.b e.row | throw "missing symbol table"
    for lib in link.source.libraries do
      let version := fun (v : Option String) => v.map fun v => (letters lib.soname,letters v)
      let some home := lib.symbols.find? fun t => t.defined && letters t.name == copied.name && version t.version == copied.version | continue
      for t in lib.symbols do
        if !t.defined || t.value != home.value then continue
        if (link.source.index[t.name]?).any fun k => !(c.x.plan.place k matches .shared ..) then continue
        for i in c.rows.getD (letters t.name) [] do
          -- LLD leaves out the versions of the other names.
          let some s := (c.v.symbol c.b i).filter fun s => s.defined && (s.version == version t.version || s.version.isNone) | continue
          let some p := raw i | throw "missing symbol table"
          let index := (c.v.tags.lookup 0x6ffffff0).bind fun a => c.v.offset c.b (a+2*i) 2
          require (s.value == copied.value && bytes c.b (p+4) % 16 == t.kind && number c.b (p+16) 8 == t.size)
            s!"`{t.name}' is not the copied variable"
          require (s.version.isSome || index.all fun p => number c.b p 2 == 1) s!"different version of `{t.name}'"
        for i in c.rows.getD (letters t.name) [] do
          let some s := (c.v.symbol c.b i).filter fun s => s.defined && s.value == copied.value && s.version.isSome | continue
          require (lib.symbols.any fun u => u.defined && u.value == home.value && u.name == t.name && s.version == version u.version)
            s!"different version of `{t.name}'"

/-- Places that the loader knows without following a reference. -/
private def Context.seeds (c : Context) : Result (Array (Step c)) := do
  let x := c.x
  let mut out := #[]
  let start := fun (k : Key) (a : Nat) (taken forced : Bool) => match x.plan.place k with
    | .inside f n off => (c.atoms[(f,n)]?).bind fun i =>
        -- The value of a thread-local symbol counts from the start of the block.
        let a := if (origin x i).tls then a+(c.v.template.map Prod.fst).getD 0 else a
        if mergeable (origin x i) then none
        else if (origin x i).code && off < (origin x i).size then match (c.enter i off a taken : Step c) with
          | .entry e => some (Step.entry {e with forced})
          | s => some s
        else if a < off then none else some (.section_ i (a-off))
    | _ => none
  let section_ := fun (at_ : Nat) ((i,off) : Nat × Nat) => (.section_ i (at_+off) : Step c)
  -- The loader only looks for the definitions that a relocation asks for.
  let asked : HashSet Nat := c.v.sites.fold (fun s _ e => s.insert e.row) {}
  for (k,row) in x.tables.rowOf.toList do
    let want := x.wantedSymbol k
    let raw := fun i => (c.v.tags.lookup 6).bind fun t => c.v.offset c.b (t+24*i) 24
    if !(x.plan.place k matches .inside .. | .layout _) then
      -- The loader only goes on without a definition if the reference is weak.
      let weak := fun n : Nat => n == 2
      for i in c.rows.getD want.name [] do
        -- With a copy of the variable in this file, the loader always finds a definition.
        if !want.defined && asked.contains i && (c.v.symbol c.b i).any fun s => !s.defined && s.version == want.version then
          require ((raw i).any fun p => weak (bytes c.b (p+4)/16) == weak x.tables.rows[row]!.binding)
            s!"different binding of {describe c k}"
          let index := (c.v.tags.lookup 0x6ffffff0).bind fun t => c.v.offset c.b (t+2*i) 2
          require (weak x.tables.rows[row]!.binding || !(index.any fun p => c.v.optional.contains (number c.b p 2)))
            s!"optional version of {describe c k}"
      continue
    let found := (c.rows.getD want.name []).filterMap fun i => ((c.v.symbol c.b i).filter fun s =>
      s.defined && s.tag == want.tag).map (i,·)
    let [(i,s)] := found | throw s!"missing or ambiguous export {describe c k}"
    let own := x.tables.rows[row]!
    let some p := raw i | throw "missing symbol table"
    let kind := bytes c.b (p+4) % 16
    -- An indirect function has the address of its PLT entry, perhaps without a size, or it
    -- is left to the loader.
    let plain := !c.indirect k || kind == 10
    -- Index one is for definitions without a version.
    if want.tag.isNone then
      if let some t := c.v.tags.lookup 0x6ffffff0 then
        require ((c.v.offset c.b (t+2*i) 2).any fun p => number c.b p 2 == 1) s!"different version of {describe c k}"
    -- The symbol can describe just the jump that a moved function has left.
    let size := number c.b (p+16) 8
    let relay := size != own.size && own.kind == 2 && (relayAt c.b c.still s.value).any (·.size == size)
    require (bytes c.b (p+4)/16 == own.binding) s!"different binding of {describe c k}"
    -- GNU ld exports a limit of the image or of a section like the variable of a library with the same name.
    let named := (x.plan.place k matches .layout _) && lends (ofLetters want.name) && x.plan.link.source.libraries.any fun l =>
      l.symbols.any fun y => y.defined && y.name == ofLetters want.name && y.kind == kind && y.size == size
    -- It gives a definition without a type or a size those of the same name elsewhere, and a weak one the type.
    let theirs := fun (_ : Unit) => if c.indirect k then [] else x.plan.link.source.namesakes (ofLetters want.name)
    let typed := kind == own.kind || c.indirect k && kind == 10 || (own.kind == 0 || own.binding == 2 && own.kind ≤ 2) && kind ≤ 2 &&
      (theirs ()).any fun (n,_) => (if n == 10 then 2 else n) == kind
    let sized := size == own.size || relay || !plain && size == 0 || own.size == 0 && (theirs ()).any (·.2 == size)
    require (named && bytes c.b (p+5) % 4 == own.visibility % 4 || typed && bytes c.b (p+5) % 4 == own.visibility % 4 && sized)
      s!"different type or size of {describe c k}"
    if let .inside f n off := x.plan.place k then
      if let some i := c.atoms[(f,n)]? then
        let d := origin x i
        if mergeable d then require (off < d.size && c.same d off s.value) s!"different contents of {describe c k}"
    out := out ++ if plain then (start k s.value true relay).toArray else #[]
    if x.plan.place k matches .layout _ || !plain then out := out.push (← c.direct k s.value 0)
  -- What the file exports although we don't. Only the check of `Means` says whether it is right.
  for k in exportable x.plan.options x.plan.link do
    if x.tables.rowOf.contains k then continue
    let (name,tag) := spareExport x.plan k
    for i in c.rows.getD name [] do
      if let some s := (c.v.symbol c.b i).filter fun s => s.defined && s.tag == tag then
        out := out ++ (start k s.value true false).toArray
  if x.plan.options.kind != .shared then
    let entry := x.plan.link.source.index[x.plan.options.entry.getD "_start"]?
    if let some k := entry then out := out ++ (start k c.v.start false false).toArray
    -- Without a definition of that name, GNU ld starts the program at the first code.
    if !x.plan.options.lazy && entry.all (x.plan.place · matches .missing) then
      if let some s := x.layout.sections.find? (·.name == ".text") then
        if let some piece := s.pieces.find? fun (i,_) => (origin x i).size != 0 then out := out.push (section_ c.v.start piece)
  -- The code of a static program leads to these.
  if c.startup.isSome then return out
  for (name,tag,size) in [(".preinit_array",32,33),(".init_array",25,27),(".fini_array",26,28)] do
    if !x.layout.has name then continue
    let some at_ := c.v.tags.lookup tag | throw s!"missing {name}"
    require (c.v.tags.lookup size == some (x.layout.size name)) s!"{name} has a different size"
    let s := x.layout.sections[x.layout.at_[name]!]!
    out := out ++ (c.arranged s at_).map (section_ 0)
  for (name,tag,symbol) in [(".init",12,x.plan.options.init),(".fini",13,x.plan.options.fini)] do
    require ((x.dynamic.lookup tag).isSome == (c.v.tags.lookup tag).isSome) s!"missing or unexpected {symbol}"
    let some k := x.plan.link.source.index[symbol]? | continue
    let some at_ := c.v.tags.lookup tag | continue
    let some s := (x.layout.at_[name]?.map (x.layout.sections[·]!)).filter (x.defined k == ·.addr) | do
      -- A function that the command names instead.
      out := out ++ (start k at_ false false).toArray
      continue
    out := out ++ (← c.pieces symbol s at_).toArray.map fun (i,a) => .section_ i a
  return out

/-- The first of `i..i+fuel` that is the end of a chain. -/
private def ends (p : Nat → Bool) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel+1, i => if p i then some i else ends p fuel (i+1)

/-- The number of dynamic symbols that the loader can find, from the hash
table that it searches. Section headers may be gone. A file has no room for more than `b.size` of anything. -/
def count (v : View) (b : ByteArray) : Nat := (Option.filter (· ≤ b.size) do
  let word := fun a => (v.offset b a 4).map fun p => number b p 4
  if let some table := v.tags.lookup 4 then return ← word (table+4)
  let table ← v.tags.lookup 0x6ffffef5
  let buckets ← (word table).filter (· ≤ b.size)
  let first ← word (table+4)
  let start := table+16+8*(← word (table+8))
  let last ← (List.range buckets).foldlM (fun m i => return max m (← word (start+4*i))) 0
  if last < first then return first
  -- The last chain ends at a word with its low bit set.
  let ends ← ends (fun i => ((word (start+4*buckets+4*(last-first+i))).getD 1)%2 == 1) b.size 0
  return last+ends+1).getD 0

/-- The processor features that the file promises to support. The loader
finds the note through both headers. -/
private def promised (v : View) (b : ByteArray) : Result Nat := do
  let [(s,_,align)] := v.access.filter (·.1.kind == 0x6474e553) | do
    require (!v.access.any (·.1.kind == 0x6474e553)) "several GNU property headers"
    return 0
  let bad := "invalid GNU properties"
  require (align == 8 && v.access.any fun (n,_,a) => n.kind == 4 && a == 8 && n.vaddr ≤ s.vaddr && s.vaddr+s.filesz ≤ n.vaddr+n.filesz) bad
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

/-- The loader finds the definitions of this file in each hash table. Without section headers, only
the hash table says how many symbols there are: a patched file can have its tables far apart. -/
private def Context.found (c : Context) : Bool :=
  let symbols := (List.range (count c.v c.b)).map (c.v.symbol c.b)
  let exports := symbols.zipIdx.filterMap fun (s,i) => if s.any View.Symbol.defined then some i else none
  let names := symbols.map fun s => (s.map View.Symbol.name).getD []
  -- GNU ld leaves out most of a table that would have no entries.
  exports.isEmpty || if number c.b 40 8 != 0 then Dynamic.checkHashes c.b c.v.segments c.v.tags names exports else
    match Dynamic.HashIndex.decodeCounted c.b c.v.segments c.v.tags names.length with
    | .ok tables => tables.all (·.valid names exports)
    | .error _ => false

/-- x86-64 uses RELA. An additional REL table cannot justify a write. Accept
only complete, mapped tables of Elf64_Rel records that do nothing, including
the empty table. A counted prefix would bypass the type check. -/
private def inertRel (v : View) (b : ByteArray) : Result Unit := do
  require ((v.tags.lookup 0x6ffffffa).getD 0 == 0) s!"{noRule}DT_RELCOUNT"
  if let some t ← Relr.Elf.table b v.segments v.tags 17 18 19 16 then
    for i in [:t.size/16] do
      require (number b (t.offset+16*i+8) 8 == 0) s!"{noRule}active x86-64 DT_REL relocation"

/-- A size needs ordinary symbol lookup. A counted RELA prefix and a
lazy PLT have different dispatch rules and cannot perform that lookup. -/
private def sizeDispatch (v : View) (b : ByteArray) : Result Unit := do
  if !v.entries.any (fun e => e.code == 32 || e.code == 33) then return
  let count := (v.tags.lookup 0x6ffffff9).getD 0
  if count != 0 then
    let some t ← Relr.Elf.table b v.segments v.tags 7 8 9 24 | throw "missing counted relocations"
    require (count ≤ t.size/24) "too many counted relocations"
    for i in [:count] do
      require (number b (t.offset+24*i+8) 8 == 8) "non-relative counted relocation"
  if !v.eager then
    if let some a := v.tags.lookup 23 then
      let n := (v.tags.lookup 2).getD 0
      if n == 0 then return
      let some p := v.offset b a n | throw "unmapped PLT relocations"
      for i in [:n/24] do
        require (![32,33].contains (number b (p+24*i+8) 4)) "lazy size relocation"

/-- What the loader is asked to do with the file as a whole. -/
private def Context.whole (c : Context) : Result Unit := do
  inertRel c.v c.b
  sizeDispatch c.v c.b
  let own := c.x.dynamic
  let names := fun (ts : List (Nat × Nat)) (tag : Nat) => (ts.filter (·.1 == tag)).map (·.2)
  let theirs := fun tag => (names c.v.tags tag).map (c.v.string c.b)
  let o := c.x.plan.options
  require (c.v.kind == o.fileType ((c.v.segments.filter (·.kind == 1)).map (·.vaddr))) "different kind of file"
  let path := fun (s : String) => (s.toUTF8.push 0).toList.map UInt8.toNat
  -- Without a name in the command, Bald as GNU ld names one that exists, or none if there is nothing to load.
  let named := o.interp == some nominalLoader && (c.v.interp == some (path "/lib64/ld-linux-x86-64.so.2") ||
    c.v.interp.isNone && c.x.plan.link.source.libraries.isEmpty)
  require (c.v.interp == o.interp.map path || named) "different interpreter"
  -- Our plan leaves a weak name to the loader. Without one it is null.
  require (c.v.interp.isSome || o.interp.isNone || c.x.asked.isEmpty) s!"{noRule}weak names without an interpreter"
  -- Nothing reads the settings for a loader in a program that has none.
  let silent := o.static && c.v.tags.isEmpty
  require (silent || c.x.plan.link.source.loads (theirs 1)) "different libraries"
  require (silent || theirs 14 == o.soname.toList.map fun s => some (letters s)) "different name of the library"
  let path := fun new => if o.runpaths.isEmpty || o.newTags != new then [] else [some (letters (":".intercalate o.runpaths))]
  require (silent || theirs 15 == path false && theirs 29 == path true) "dynamic search paths differ"
  let symbolic := fun (ts : List (Nat × Nat)) => (ts.lookup 16).isSome || (ts.lookup 30).getD 0 &&& 2 == 2
  -- A program is the first place where a loader looks for its names, so there it changes nothing. LLD sets it anyway.
  require (!c.x.plan.shared || symbolic own == symbolic c.v.tags) "symbolic binding differs"
  -- Only a loader binds functions.
  require (c.v.tags.isEmpty || o.now == eager c.v) "functions are bound at a different time"
  require (manners c.x.plan.shared own == manners c.x.plan.shared c.v.tags) "different loader flags"
  -- DT_FLAGS repeats a bit of the other flags. GNU ld leaves it out with --disable-new-dtags.
  require ((c.v.tags.lookup 30).getD 0 &&& 1 == 0 || o.origin) "different loader flags"
  -- PHDRS in a script can leave out the header that points to them.
  let listed := c.x.layout.segments.any (·.kind == 0x6474e553)
  require ((← promised c.v c.b) == if listed then c.features.val else 0) "different GNU properties"
  require c.found "invalid symbol hash table"
  require (c.v.template.all fun t => t.2.1 ≤ t.2.2.1) "invalid TLS segment"
  c.trampoline

/-- The memory of all compared sections, in order. That of the program also has the
jumps that moved functions have left, which belong to no section. -/
def Report.spans {table : Array Unwind.Row} (r : Report x v b table) (thread : Bool := false) : List Piece :=
  let own := r.contents.toList.filterMap fun s =>
    let d := origin x s.atom
    if d.size == 0 || (if thread then !d.tls else d.zero && d.tls) then none else some (s.base,d.size,s.atom)
  let own := if thread then own else
    -- Folded functions leave one jump.
    (r.moved.toList.map fun (_,m) => (m.relay.start,m.relay.size,x.plan.atoms.size)).eraseDups ++ own
  own.mergeSort fun s t => s.1 ≤ t.1

/-- The pages of our own file that become read-only. -/
def sealed (x : Image) : Option (Nat × Nat) :=
  (x.layout.segments.find? (·.kind == 0x6474e552)).map fun s => (s.addr/4096*4096,(s.addr+s.memsz)/4096*4096)

/-- After startup the program can write what it can write in our file. If the file has
any protection, it can write nothing else. -/
def Kept (v : View) (s : Contents x v b) : Prop :=
  let d := origin x s.atom
  let a := x.layout.atoms[s.atom]!
  d.size = 0 ∨ !d.writes ∨ d.zero && d.tls ∨
    (((sealed x).all fun (p,q) => q ≤ a || a+d.size ≤ p) = true → open_ v s.base d.size) ∧
      (hardened x v = true → ((sealed x).any fun (p,q) => p ≤ a && a+d.size ≤ q) = true → shields v s.base d.size)

instance (v : View) (s : Contents x v b) : Decidable (Kept v s) := by unfold Kept; infer_instance

/-- Calls that bind on first use need their words of the GOT to stay writable. -/
def callSlot (v : View) (a : Nat) : Bool :=
  !eager v && (v.tags.lookup 23).any fun _ => (v.sites[a]?).any fun e => v.machine.request e.code == some .jump

/-- The loader protects the tables that it filled in, as well as the sections. -/
structure Protected {x : Image} {b : ByteArray} {table : Array Unwind.Row} (v : View) (r : Report x v b table) : Prop where
  sections : ∀ s ∈ r.contents.toList, Kept v s
  /-- Words that only the loader writes. -/
  words : hardened x v = true → ∀ w ∈ r.references.toList, w.use = .address → w.field ≠ w.site →
    (if callSlot v w.site then open_ v w.site 8 else shields v w.site 8) = true
  dynamic : hardened x v = true → ∀ s ∈ v.segments, s.kind = 2 → shields v s.vaddr s.memsz = true
  /-- A file that asked for no protection has none. -/
  absent : x.plan.options.relro = false → shielded v = none

/-- Sections that the program needs although nothing refers to them. Notes and
retained sections are for other programs. -/
def required (x : Image) : List Nat :=
  let named := x.plan.options.undefined.filterMap fun name => do
    let .inside f n _ := x.plan.place (← x.plan.link.source.index[name]?) | none
    return (f,n)
  (List.range x.plan.atoms.size).filter fun i =>
    let a := x.plan.atoms[i]!
    a.data.size != 0 && !a.data.zero && (Live.implicit a.data || named.contains (a.file,a.data.index))

/-- Only constant sections can share an address, and only if the command asks
for it. -/
def shareable (x : Image) (folding : Option Folding) (i : Nat) : Bool :=
  folding.isSome && i < x.plan.atoms.size && constant (origin x i)

/-- The kernel and startup code read the program headers. A header has one place in memory
and in the file, and PT_PHDR is the table itself, where LLD can leave space for headers that it
drops. The loader makes whole pages read-only, so GNU ld can round PT_GNU_RELRO up past the end of
its segment. Those pages are there, and hold no data that has to stay writable. Memory is
writable and executable at once, or cannot be read, only if some of ours is. The stack is
executable if and only if ours is. If an object has no note about it, GNU ld can also make it
executable, or leave out the header. LLD ignores the notes. -/
private def Context.headers (c : Context) (r : Report c.x c.v c.b c.table) : Result Unit := do
  let ours := fun (p : Nat → Bool) => c.x.layout.segments.any fun s => s.kind == 1 && p s.flags
  for (s,f,_) in c.v.access do
    if s.kind == 1 && s.memsz != 0 then
      require (f &&& 3 != 3 || ours (· &&& 3 == 3)) "a segment is writable and executable"
      require (f &&& 4 != 0 || ours (· &&& 4 == 0)) "a segment cannot be read"
  for s in c.v.segments do
    if s.filesz != 0 && [2,3,4,6,7,0x6474e550,0x6474e552,0x6474e553].contains s.kind then
      require (c.v.offset c.b s.vaddr s.filesz == some s.offset) "inconsistent program headers"
    if s.kind == 6 then
      require (s.offset == number c.b 32 8 && 56*number c.b 56 2 ≤ s.filesz) "inconsistent program headers"
    if s.kind == 0x6474e552 then
      let first := s.vaddr/4096*4096
      let stop := (s.vaddr+s.memsz)/4096*4096
      require (c.v.access.any fun (t,f,_) => t.kind == 1 && f &&& 2 != 0 && t.vaddr ≤ s.vaddr &&
        s.vaddr ≤ t.vaddr+t.memsz && stop ≤ (t.vaddr+t.memsz+4095)/4096*4096) "RELRO segment without writable memory"
      for o in c.x.layout.sections do
        if o.region != .data then continue
        for (i,_) in o.pieces do
          if (origin c.x i).size == 0 then continue
          if let some base := r.sections[i]? then
            require (base+(origin c.x i).size ≤ first || stop ≤ base) "writable data in the RELRO segment"
  let files := c.x.plan.link.source.files.toList.filter (!·.path.startsWith "<")
  let silent := fun (f : ObjectFile) => !f.sections.any (·.name == ".note.GNU-stack")
  for s in c.x.layout.segments do
    if s.kind == 0x6474e551 then
      let same := match c.v.access.find? (·.1.kind == s.kind) with
        | some (_,f,_) => f &&& 1 == s.flags &&& 1 || f &&& 1 == 1 && !c.x.plan.options.lazy && files.any silent
        | none => files.any silent
      require same "inconsistent program headers"

structure Agreement (x : Image) (b : ByteArray) (folding : Option Folding) where
  view : View
  startup : Option (Nat × Nat)
  read : View.read b x.machine startup = .ok view
  table : Array Unwind.Row
  report : Report x view b table
  guarded : Protected view report
  /-- A private section is known only by its references. If they led into
  another section, the two would overlap. -/
  apart : Compare.apart (shareable x folding) report.spans = true
  /-- The same in the block of a thread. -/
  threads : Compare.apart (fun _ => false) (report.spans true) = true
  /-- What has to be kept is there. -/
  kept : ∀ i ∈ required x, report.contents.any (·.atom == i) = true
  /-- Each old address leads to where the function now is. -/
  landed : ∀ m ∈ report.moved.toList, m.2.lands report.contents = true
  /-- The one address of a place in code, for everything that needs it. -/
  address : Nat × Nat → Nat
  single : ∀ t ∈ report.taken.toList, address t.1 = t.2

/-- At most one of the functions at an address may be one that the program can
tell from others. -/
private def Folding.distinct (f : Folding) (x : Image) (spans : List Piece) : Result Unit := do
  let unique := f.unique x.plan
  let mut last := none
  for (base,_,i) in spans do
    let some a := x.plan.atoms[i]? | continue
    if !unique.contains (a.file,a.data.index) then continue
    require (last != some base) s!"({a.data.name}) shares its address, which the program can compare"
    last := some base

/-- The bytes that a linker leaves alone. It can change the code around a relocation, but only the word itself of data. -/
private def settled (d : Contribution) : List Nat := (List.range d.size).filter fun q => d.relocs.all fun r =>
  if d.code then q+8 ≤ r.offset || r.offset+32 ≤ q else q < r.offset || r.offset+8 ≤ q

/-- Find a section that nothing refers to by its contents, outside all others, or else with one that it is folded into.
The bytes near relocations are unknown, so what they refer to has to agree too. `taken` holds the
places of the first `old` sections of the report, in order. -/
private def Context.find (c : Context) (fuel : Nat) (taken : Array Span) (old : Nat) (r : Report c.x c.v c.b c.table) (i : Nat) :
    Result (Report c.x c.v c.b c.table) := do
  let d := origin c.x i
  let a := c.x.plan.atoms[i]!
  let later := (r.contents.extract old).toList.map fun s => (s.base,(origin c.x s.atom).size)
  let known := settled d
  let ways := if shareable c.x c.freedom.folds i then [false,true] else [false]
  let mut why := ""
  -- Nothing recognizes a table of addresses, so look for all inputs of its output section at once, at their distances in our link.
  let table : List (Nat × Int) := if !known.isEmpty then [] else
    (c.x.layout.sections.toList.findSome? fun s => (s.pieces.toList.find? (·.1 == i)).map fun (_,off) =>
      s.pieces.toList.map fun (j,o) => (j,(o : Int)-off)).getD []
  for (sharing,parts) in (if table.length < 2 then [] else [(false,table)]) ++ ways.map fun sharing => (sharing,[(i,(0 : Int))]) do
    for (s,flags,_) in c.v.access do
      -- Other programs read notes by their segment.
      if s.kind != (if d.kind == 7 then 4 else 1) || flags &&& Contribution.needs d != Contribution.needs d then continue
      let first := alignUp s.vaddr d.align
      for n in [:(s.filesz+s.vaddr-first)/d.align+1] do
        let at_ := first+n*d.align
        if s.vaddr+s.filesz < at_+d.size then break
        let p := s.offset+(at_-s.vaddr)
        if known.all (fun q => bytes c.b (p+q) == bytes d.data q) && (beside taken at_ d.size ++ later).all (fun (a,n) =>
            a+n ≤ at_ || at_+d.size ≤ a || sharing && (a,n) == (at_,d.size)) then
          match follow c fuel (parts.map fun (j,o) => (j,((at_ : Int)+o).toNat)) r with
          | .ok r => return r
          | .error e => why := s!" ({e})"
  throw s!"{c.x.plan.link.source.files[a.file]!.path}:({d.name}) has to be kept, but is not in the file{why}"

private def compared (x : Image) (b : ByteArray) (freedom : Freedom) (ranks : Array Nat) : Result (Agreement x b freedom.folds) := do
  require (x.machine == .x86) "comparisons need an x86-64 file"
  let startup ← startup b
  match seen : View.read b x.machine startup with
  | .error e => throw e
  | .ok v =>
    let atoms := x.plan.atoms.zipIdx.foldl (fun m (a,i) => m.insert (a.file,a.data.index) i) {}
    -- The hash table of GNU ld says too few if the file defines no name, but relocations show the others.
    require (v.entries.all fun e => e.row*24 ≤ b.size) "a relocation for a symbol that the file does not have"
    let symbols := count v b
    let many := v.entries.foldl (init := symbols) fun n e => if e.row == 0 then n else max n (e.row+1)
    let rows := (List.range many).foldl (init := {}) fun (m : HashMap (List Nat) (List Nat)) i =>
      match v.symbol b i with
      | some s => m.insert s.name (i::m.getD s.name [])
      | none => m
    let mut frames : HashMap Nat (List (Nat × Frames.Record × Frames.Record)) := {}
    let (records,own) ← if startup.isSome then registered v b else pure (none,#[])
    let search := (v.unwind b).map (·.2)
    let header := x.layout.has ".eh_frame_hdr" || records.isSome && search.isSome
    let made := header || records.isSome
    if made then
      for i in [:x.plan.atoms.size] do
        let a := x.plan.atoms[i]!
        if !Frames.named a.data then continue
        let mut headers : HashMap Nat Frames.Record := {}
        for r in ← Frames.records a.data do
          let some start := r.cie | do
            headers := headers.insert r.start r
            continue
          let some header := headers[start]? | throw "missing CIE"
          let .inside f n _ := x.plan.place (x.plan.link.key a.file (← r.subject).symbol) | continue
          let some j := atoms[(f,n)]? | continue
          frames := frames.insert j ((i,r,header)::frames.getD j [])
    let table := if header then search.getD #[] else own
    let sorted ← need _ "unsorted search table"
    let spans := ((writes v b).mergeSort fun s t => s.1 ≤ t.1).toArray
    let ordered ← need _ "overlapping relocations"
    let c : Context := ⟨freedom,x,v,b,atoms,rows,spans,ordered.down,fun w hw => by simpa [spans] using hw,table,sorted.down,frames,startup,records,⟨_,rfl⟩,ranks⟩
    c.whole
    let seeds ← c.seeds
    -- Each frame record can name its header once more, and two symbols each output section.
    let relocs := x.plan.atoms.foldl (fun n a => n+a.data.relocs.size*(if Frames.named a.data then a.data.size else 1)) 0
    let fuel := 1+seeds.size+3*x.plan.atoms.size+relocs
    let (r,next) ← c.notes {} seeds []
    let r : Report x v b table ← follow c fuel next r
    let mut grown : Report x v b table ← follow c fuel (← c.tables r) r
    -- What two names of a script enclose can lead to more names.
    for _ in [:x.layout.sections.size+1] do
      let before := grown.edges.size
      grown ← follow c fuel (ranges x grown.edges.toArray) grown
      if grown.edges.size == before then break
    let r ← follow c fuel (walked x grown.sections) grown
    let r ← c.resolvers fuel r
    require (!r.sections.isEmpty) "nothing to start from"
    -- Those that are easy to recognize come first, and tables of addresses last.
    let left := ((required x).filter fun i => !r.sections.contains i).map fun i => (i,(settled (origin x i)).length)
    let left := ((left.filter (·.2 != 0)) ++ left.filter (·.2 == 0)).map (·.1)
    let taken := if left.isEmpty then #[] else (r.spans.map fun (a,n,_) => (a,n)).toArray
    let r : Report x v b table ← left.foldlM (fun s i => if s.sections.contains i then pure s else c.find fuel taken r.contents.size s i) r
    names x v b symbols
    placed x v b r.sections r.edges.toArray !r.moved.isEmpty
    c.inOrder r
    let absent ← need (x.plan.options.relro = false → shielded v = none) "protection that the command turns off"
    c.headers r
    started x b r.sections
    for (i,base) in r.sections.toList do
      if !Frames.named (origin x i) then continue
      -- The startup files have a symbol here. Records of files before them do not count.
      let file := x.plan.atoms[i]!.file
      require (records.any fun s => s.contains base) "the program registers other unwind records"
      require (records.any fun s => s.toList.any fun a => (v.offset b a 4).any (number b · 4 == 0)) "unterminated unwind records"
      require (r.frames.all fun f => x.plan.atoms[f.atom]!.file ≤ file || base ≤ f.at_) "the program does not register all unwind records"
    c.copies
    let spots := r.contents.map fun s => (s.base,origin x s.atom)
    edges x r.edges (startup.getD (0,0)) spots
    exported v b symbols spots
    metadata x b
    let r : Report x v b table := if r.moved.isEmpty then r else
      let index : HashMap Nat Nat := r.contents.zipIdx.foldl (fun m (s,i) => m.insert s.atom i) {}
      {r with moved := r.moved.map fun _ m => {m with index := index.getD m.atom 0}}
    let landed ← need (∀ m ∈ r.moved.toList, m.2.lands r.contents = true) "an old address leads elsewhere"
    let known : HashMap (Nat × Nat) Nat := r.taken.foldl (fun m (k,a) => m.insertIfNew k a) {}
    let twice := match r.taken.find? fun t => known.getD t.1 0 != t.2 with
      | some ((i,off),place) =>
        let a := x.plan.atoms[i]!
        let hex := fun n => String.ofList (Nat.toDigits 16 n)
        s!" {x.plan.link.source.files[a.file]!.path}:({a.data.name}+0x{hex off}): 0x{hex (known.getD (i,off) 0)} and 0x{hex place}"
      | none => ""
    let single ← need (∀ t ∈ r.taken.toList, known.getD t.1 0 = t.2) ("two addresses for one function"++twice)
    let threads ← need (apart (fun _ => false) (Report.spans r true) = true) "thread-local sections overlap"
    let apart ← need (apart (shareable x freedom.folds) (Report.spans r) = true) "sections overlap"
    if let some f := freedom.folds then f.distinct x r.spans
    let kept ← CoreLink.needAll (required x) (fun i => r.contents.any (·.atom == i) = true) fun _ => "a section that has to be kept is missing"
    let sections ← need (∀ s ∈ r.contents.toList, Kept v s) "different protection of a section after startup"
    let words ← need (hardened x v = true → ∀ w ∈ r.references.toList, w.use = .address → w.field ≠ w.site →
      (if callSlot v w.site then open_ v w.site 8 else shields v w.site 8) = true) "a word of the GOT is not protected"
    let dynamic ← need (hardened x v = true → ∀ s ∈ v.segments, s.kind = 2 → shields v s.vaddr s.memsz = true)
      "the dynamic section is not protected"
    return ⟨v,startup,seen,_,r,⟨sections.down,words.down,dynamic.down,absent.down⟩,apart.down,threads.down,kept.down,landed.down,(known.getD · 0),single.down⟩

/-- If a command names a loader and no library, GNU ld and Bald make a program at a fixed address that has no loader.
Then our plan has none either, and nothing can supply a missing name. -/
def unloaded (x : Image) (b : ByteArray) : Image :=
  let o := x.plan.options
  let headers := (List.range (number b 56 2)).map fun i => number b (number b 32 8+56*i) 4
  if o.kind == .exec && x.plan.link.source.libraries.isEmpty && !headers.contains 3 && !headers.contains 2 then
    -- Nobody else can use its names.
    {x with plan := {x.plan with options := {o with interp := none}}, tables := {x.tables with rows := #[default], rowOf := {}}} else x

/-- Two loaders find the same definition for each name, library and version. -/
def Agree (w v : View) (own b : ByteArray) (c d : View.Choice) : Prop :=
  ∀ i j s t, w.symbol own i = some s → v.symbol b j = some t → s.name = t.name → s.version = t.version →
    c.find i = d.find j ∧ c.module i = d.module j ∧ c.block i = d.block j ∧ c.thread i = d.thread j

/-- Compare a file with the plan. In LLD's mode, sections of archive members may also have Bald's order. -/
def run (x : Image) (b : ByteArray) (freedom : Freedom := {}) : Result (Agreement x b freedom.folds) :=
  match compared x b freedom #[] with
  | .ok a => .ok a
  | .error e =>
    let ranks := Bald.ranks x.plan
    if ranks.isEmpty || e.startsWith "unsupported" then .error e else
      match compared x b freedom ranks with
      | .ok a => .ok a
      | .error other => .error (if other.startsWith "unsupported" || other == e then other else s!"{e}, or with Bald's order of archive members: {other}")

/-- Whatever the loader chooses, a reference followed in the other file has
the same value as a word of ours that stands for the same symbol. -/
theorem same_value {x : Image} {own b : ByteArray} {w v : View} (facts : Facts x own w) (r : Reference x v b)
    (address : r.use = .address)
    {site : Nat} (ours : x.denotes (w.word own site) r.key r.addend) (dynamic : x.plan.dynamic r.key = true)
    (loaded : x.symbol r.key = 0) (wide : x.machine.space = 2^64) (c d : View.Choice) (agree : Agree w v own b c d) :
    ∃ g e, w.word own site = some g ∧ v.word b r.site = some e ∧ g.eval c = e.eval d := by
  obtain ⟨row,hrow,s,hs,name,version⟩ := r.bound
  simp only [rowAt,address,reduceCtorEq,ite_false,Option.mem_def,Option.bind_eq_some_iff] at hrow
  obtain ⟨e,he,hrow⟩ := hrow
  rcases ours with ⟨word,known⟩ | ⟨nonzero,_⟩
  · obtain ⟨i,hi⟩ := Option.isSome_iff_exists.mp (known dynamic)
    have mine := facts.symbols (r.key,i) (HashMap.mem_toList_iff_getElem?_eq_some.mpr hi)
    refine ⟨_,e,word,he,?_⟩
    have shape : e = .found row (r.addend % 2^64).toNat := by
      cases e <;> simp_all [Use.row]
    subst shape
    have := (agree i row _ s mine hs name.symm version.symm).1
    simp only [Image.target,dynamic,ite_true,hi,Option.getD_some,View.Word.eval,this,wide]
    rfl
  · exact absurd loaded nonzero

/-- Two files that both compare equal to the plan agree in every reference to
a symbol, including the module and offsets of thread-local ones. -/
theorem same_reference {x : Image} {own b : ByteArray} {w v : View} (l : Reference x w own) (r : Reference x v b)
    (key : l.key = r.key) (use : l.use = r.use) (addend : l.addend = r.addend) (word : r.use ≠ .descriptor)
    (c d : View.Choice) (agree : Agree w v own b c d) :
    ∃ g e, w.word own l.site = some g ∧ v.word b r.site = some e ∧ g.eval c = e.eval d := by
  obtain ⟨i,hi,s,hs,ns,vs⟩ := l.bound
  obtain ⟨j,hj,t,ht,nt,vt⟩ := r.bound
  rw [key] at ns vs
  have same := agree i j s t hs ht (ns.trans nt.symm) (vs.trans vt.symm)
  rw [use,addend] at hi
  simp only [rowAt,word,ite_false,Option.mem_def,Option.bind_eq_some_iff] at hi hj
  obtain ⟨g,hg,hi⟩ := hi
  obtain ⟨e,he,hj⟩ := hj
  refine ⟨g,e,hg,he,?_⟩
  cases u : r.use <;> cases g <;> cases e <;> simp_all [Use.row,View.Word.eval]

/-- The GOT entry of the symbol is such a word. -/
theorem slot_denotes {x : Image} {own : ByteArray} {w : View} (facts : Facts x own w) {k : Key} {n : Nat}
    (slot : (.address,k,n) ∈ x.plan.slots.toList) : x.denotes (w.word own (x.word n)) k 0 :=
  facts.slots _ slot rfl

/-- So is a pointer in the inputs. -/
theorem pointer_denotes {x : Image} {own : ByteArray} {w : View} (facts : Facts x own w) {f : Image.Field}
    (field : f ∈ x.fields.toList) (whole : f.rule.pointer x.machine.word = true) (present : ¬x.absent f) :
    x.denotes (w.word own f.addr) (x.fieldKey f) f.reloc.addend :=
  (facts.words f field whole).resolve_right fun h => present h.1

/-- Two compared sections do not share memory, unless identical code folding
has put them at one address. -/
theorem sections_apart {x : Image} {b : ByteArray} {f : Option Folding} (a : Agreement x b f) :
    a.report.spans.Pairwise (Apart (shareable x f)) := apart_spec a.apart

theorem required_found {x : Image} {b : ByteArray} {f : Option Folding} (a : Agreement x b f) {i : Nat}
    (needed : i ∈ required x) : ∃ s ∈ a.report.contents, s.atom = i := by
  obtain ⟨s,hs,eq⟩ := Array.any_eq_true'.mp (a.kept i needed)
  exact ⟨s,hs,by simpa using eq⟩

/-- Memory after the loader, which keeps the bytes of the file except where a
relocation writes. Calls bind functions by writing the same places again. -/
def Loads (v : View) (b : ByteArray) (bias : Nat) (memory : Nat → Nat) : Prop :=
  ∀ a n p q, v.offset b a n = some p → q < n → (∀ w ∈ writes v b, a+q < w.1 ∨ w.1+w.2 ≤ a+q) →
    memory (bias+a+q) = bytes b (p+q)

/-- A compared section has its input bytes in memory, except near
relocations, whichever functions have been bound. -/
theorem loaded_byte {x : Image} {b : ByteArray} {v : View} (s : Contents x v b) {bias : Nat} {memory : Nat → Nat}
    (loads : Loads v b bias memory) (solid : (origin x s.atom).zero = false) {q : Nat}
    (inside : q < (origin x s.atom).size) (away : touched s.loose q = false) :
    memory (bias+s.base+q) = bytes (origin x s.atom).data q := by
  have copied := s.copied
  have kept := s.kept
  have some_ : (origin x s.atom).size ≠ 0 := by omega
  simp only [some_,solid,ite_false,Bool.false_eq_true] at copied
  obtain ⟨_,p,hp,same⟩ := copied
  have at_ := List.all_eq_true.mp same q (List.mem_range.mpr inside)
  rw [away,Bool.or_false,beq_iff_eq] at at_
  rw [loads s.base _ p q hp inside ?_,at_]
  intro w hw
  rcases kept with h | h | h
  · exact absurd h some_
  · simp [solid] at h
  · rcases h w hw with h | h | h
    · exact .inr (by omega)
    · exact .inl (by omega)
    · rw [whole,anyNear_eq] at h
      rw [touched,anyNear_eq] at away
      obtain ⟨f,hf,ok⟩ := Array.any_eq_true'.mp h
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
