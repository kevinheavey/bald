import MachoLinkAudit

/-! What a finished Mach-O image must preserve of the files it was linked from, whichever linker wrote it.

A link gives each piece of the inputs that the program uses an address (`Image`). `Explains` says that one such choice accounts
for the whole file: at the address of each piece memory holds its bytes, and each relocated field holds what
its relocation gives for the definition that its symbol stands for. The same goes for the entry point, exports,
libraries, initializers and unwind records. So wherever the system enters the image, it finds the input program.

Cells, stubs and thunks are the linker's own business. A field may use any cell that holds the right address and any
stub that leads there (`Seen.Cell`, `Link.Leads`). Pieces that nothing needs may be missing or present, and so may
other data in between. Symbol tables count only as far as dyld reads them. -/
namespace MachoLink.Meaning
open CoreLink
open Std

/-! ## The finished file -/

/-- Where dyld looks for a name. Libraries go by their install names, since each file numbers them in its own way. -/
inductive Source where
  | library (install : String)
  | main | flat | self
  /-- All images that define the name, where the first one wins. -/
  | weak
  deriving DecidableEq, Hashable, Repr, Inhabited

/-- What dyld puts into a pointer. -/
inductive Word where
  /-- An address of this image, and the byte above it. -/
  | here (address high : Nat)
  | name (source : Source) (name : String) (addend : Int) (optional : Bool)
  deriving DecidableEq, Hashable, Repr, Inhabited

/-- A pointer's words, each with the stage at which dyld writes it: 0 at the start, 1 once every image is there, 2 at the first call. -/
abbrev Words := List (Nat × Word)

/-- A file, and what the system finds in it. -/
structure Seen where
  bytes : ByteArray
  view : View
  runtime : Runtime.Contents
  pointers : HashMap Nat Words
  /-- The unwinder's rows, by where they start. -/
  rows : Array Runtime.Compact.Row

def source (v : View) : Origin → Source
  | .library k => .library ((v.dependencies[k]?).elim "" (·.installName))
  | .main => .main
  | .flat => .flat
  | .self => .self
  | .weak => .weak

def word (v : View) (p : Pointer) : Word :=
  match p.word with
  | .rebase a => .here a p.high
  -- Only at the start does it matter whether a name may be missing. Later, a missing one leaves the pointer as it is.
  | .bind o name addend optional => .name (source v o) name addend (optional && p.stage.rank != 1)

/-- What is in a file, given what the two checkers find there. -/
def seen (b : ByteArray) (v : View) (c : Runtime.Contents) : Seen where
  bytes := b
  view := v
  runtime := c
  pointers := (Pointer.sorted v.pointers.toList).reverse.foldl (init := {}) fun m p =>
    m.insert p.address ((p.stage.rank,word v p) :: m.getD p.address [])
  rows := c.unwind.toArray

namespace Seen
variable (x : Seen)

def words (address : Nat) : Words := x.pointers.getD address []

/-- A number that the file stores at an address. -/
def number (address width : Nat) : Option Nat := x.view.number x.bytes address width

/-- The section around an address that is not at its end. -/
def around (address : Nat) : Option OutputSection :=
  x.view.sections.find? fun s => s.address ≤ address && address < s.address+s.size

/-- Only dyld writes to cells: S_NON_LAZY_SYMBOL_POINTERS, S_LAZY_SYMBOL_POINTERS and S_THREAD_LOCAL_VARIABLE_POINTERS. -/
def cells (address : Nat) : Bool := (x.around address).any fun s => [6,7,0x14].contains s.type

/-- The sections that dyld copies for each thread, from the first to the last. -/
def template : Option (Int × Int) :=
  let parts := x.view.sections.toList.filter fun s => [0x11,0x12].contains s.type
  match parts.head?, parts.getLast? with
  | some a, some b => some (a.address,b.address+b.size)
  | _, _ => none

end Seen

/-! ## The inputs -/

/-- What a command links: its options and files with a definition for each name (`job`), and the files cut into pieces. -/
structure Link where
  job : Job
  pieces : Pieces
  /-- Names that some file, or the command line, cannot do without. -/
  strict : HashSet String
  /-- For each piece the optimization hints about instructions in it, by their offsets. -/
  hints : Array (List (Nat × List Nat))
  /-- Functions and exception tables that can share an address with others, since nobody can tell. -/
  unseen : HashSet Nat
  deriving Inhabited

/-- Share out the hints of all files among the pieces. A linker cannot use one about several pieces. -/
def hintsOf (j : Job) (pieces : Pieces) : Array (List (Nat × List Nat)) := Id.run do
  let mut out := Array.replicate pieces.all.size []
  for f in j.resolved.files, file in [0:j.resolved.files.size] do
    if f.hints.isEmpty then continue
    let locate : Nat → Option (Nat × Nat) := fun a => do
      let k ← f.sections.findIdx? fun s => s.address ≤ a && a < s.address+s.size && !s.dropped
      pieces.locate j.resolved file k a
    for (kind,places) in f.hints do
      if let some ((i,_) :: _) := places.mapM locate then
        if let some offsets := places.mapM fun a => (locate a).bind fun (k,offset) => if k == i then some offset else none then
          out := out.modify i ((kind,offsets) :: ·)
  return out

/-- A definition that the link may hide, since its compiler needs no address of its own for it: N_WEAK_DEF with N_WEAK_REF, from C++ templates
and inline functions. Swift promises an address of its own only to functions that Objective-C calls. -/
def _root_.MachoLink.Symbol.anonymous (s : Symbol) : Bool :=
  s.desc &&& 0xc0 == 0xc0 && !s.hidden || s.name.startsWith "_$s" && !s.name.endsWith "To"

/-- Functions that other images do not see, and whose address nothing takes but calls. Linkers for macOS make one of several that do
the same. These then have one unwind record, and so one exception table. -/
def unseenOf (j : Job) (pieces : Pieces) : HashSet Nat := Id.run do
  let r := j.resolved
  -- Names of which some definition isn't anonymous.
  let mut named : HashSet String := {}
  let mut free : HashSet Nat := {}
  let mut seen : HashSet Nat := {}
  for f in r.files do
    for s in f.symbols do
      if let .inside _ := s.location then
        if s.external && !s.anonymous then named := named.insert s.name
  for f in r.files, file in [0:r.files.size] do
    for s in f.symbols do
      if let .inside k := s.location then
        if let some (i,_) := pieces.locate r file k s.value then
          if s.external && !named.contains s.name then free := free.insert i
          if s.external && !s.hidden && s.desc &&& 0xc0 != 0xc0 then seen := seen.insert i
  for p in pieces.all do
    if let some file := p.file then
      if p.isFrame || p.segment == "__DWARF" then continue
      for q in p.fixups do
        if ((Reloc.rule j.arch q.kind).map (·.reach)) = some .call then continue
        -- A label of the compiler stands for the function that it is in.
        let (own,label) := match q.target with
          | .symbol k => match r.referent file k with
            | .global name => (named.contains name,false)
            | .own f k => match (r.files[f]?).bind (·.symbols[k]?) with
              | some s => (!s.anonymous && !s.name.startsWith "l",s.name.startsWith "l")
              | none => (true,false)
          | .section_ _ => (false,true)
        for e in ends r.files[file]! q (p.address+q.offset) ((CoreLink.field p.data q.offset q.kind.width).toOption.getD 0) do
          if let some (i,_) := pieces.reach r file (p.behind r.files[file]! q) e then
            if own || label && !free.contains i then seen := seen.insert i
  return HashSet.ofList ((List.range pieces.all.size).filter fun i =>
    (pieces.all[i]!.flags &&& 0x80000400 != 0 || pieces.all[i]!.name == "__gcc_except_tab") && !seen.contains i)

def Link.make (j : Job) : Result Link := do
  let pieces ← Pieces.make j.resolved
  return ⟨j,pieces,j.strict,hintsOf j pieces,unseenOf j pieces⟩

/-- A definition that no other file can have as well: neither weak nor tentative. -/
def _root_.MachoLink.Symbol.strong (s : Symbol) : Bool := s.claim.any fun c => !c.weak && c.common.isNone

def Link.symbol? (l : Link) (file symbol : Nat) : Option Symbol := (l.job.resolved.files[file]?).bind (·.symbols[symbol]?)

/-- **Selection.** Each name has the definition that counts. Files that do not contradict each other have at most one strong one. -/
structure Link.Chosen (l : Link) : Prop where
  strong : ∀ f k s, l.symbol? f k = some s → s.strong = true → ∃ c ∈ l.job.resolved.chosen s.name, c.file = f ∧ c.symbol = k
  /-- Each chosen definition is one, and has that name. -/
  honest : ∀ g ∈ l.job.resolved.table.globals.toList, l.job.resolved.Honest g
  /-- An alias means the same as its target. -/
  follows : ∀ g ∈ l.job.resolved.table.globals.toList, l.job.resolved.Follows g

/-! ## The choices of a linker -/

/-- What a field uses to refer to its symbol, by address. -/
structure Choice where
  slot : Option Nat := none
  stub : Option Nat := none
  thread : Option Nat := none
  /-- Whether an alias stands for itself here, and not for its target. -/
  renamed : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- One way to explain a file. -/
structure Image where
  /-- Where each piece went. -/
  place : Array (Option Nat)
  /-- For each fixup of each piece. -/
  choices : Array (Array Choice) := #[]
  /-- For each piece, instructions `adrp` that became `nop`, since the register holds that page already, with what they were. -/
  skipped : Array (List (Nat × Nat)) := #[]
  deriving Inhabited

def Image.at (im : Image) (i : Nat) : Option Nat := (im.place[i]?).join

/-- What fixup `k` of piece `i` uses. -/
def Image.choice (im : Image) (i k : Nat) : Choice := ((im.choices[i]?).bind (·[k]?)).getD {}

/-- The address of an offset in a piece. -/
def Image.spot (im : Image) : Nat × Nat → Option Nat
  | (i,offset) => (im.at i).map (·+offset)

namespace Link
variable (l : Link)

def files : Array ObjectFile := l.job.resolved.files

/-- The name itself, if it is an alias of a definition here. Linkers may ask dyld for either name. -/
def itself (name : String) : Option String :=
  let r := l.job.resolved
  if (r.aliased name).isSome && !((r.home (r.named name)) matches .outside _ | .missing) then some name else none

/-- The same for the name that a symbol has in its file. -/
def via (file i : Nat) : Option String := do
  let s ← (l.files[file]?).bind (·.symbols[i]?)
  if s.external && l.job.resolved.referent file i == l.job.resolved.named s.name then l.itself s.name else none

/-- Whether dyld may replace the definition by another image's. `via` is the alias that it is asked for, if any. -/
def shared (r : Referent) (via : Option String := none) : Bool :=
  match r, via with
  | .global name, some n => (l.job.resolved.chosen name).any (·.claim.weak) && l.job.visible n
  | .global name, none => l.job.shared name
  | .own .., _ => false

/-- Whether the program can start without the name. -/
def optional (name : String) : Bool :=
  !l.strict.contains name || match l.job.resolved.home (.global name) with
    | .outside ⟨.library k,_,_⟩ => l.job.linked[k]!.loading == .weak
    | _ => false

/-- What the relocation formulas need to know about a symbol. `base` is the address of the Mach header. -/
def resolve (im : Image) (base : Nat) (c : Choice) (r : Referent) (via : Option String := none) : Option Reloc.Resolved :=
  let made : Reloc.Resolved := {
    home := .outside, coalesced := l.shared r via
    stub := c.stub.map Int.ofNat, slot := c.slot.map Int.ofNat, thread := c.thread.map Int.ofNat }
  match l.job.resolved.home r with
  | .missing => none
  | .outside p => some { made with descriptor := p.threadLocal }
  | .absolute v => some { made with home := .constant v }
  | .header => some { made with home := .image base }
  | h => do
    let a ← im.spot (← l.pieces.of l.job.resolved h)
    let descriptor := match h with
      | .inside f k _ => ((l.files[f]?).bind (·.sections[k]?)).any (·.type == 0x13)
      | _ => false
    return { made with home := .image a, descriptor }

/-- The address of a symbol of this image. -/
def address (im : Image) (base : Nat) (r : Referent) : Option Nat :=
  match (l.resolve im base {} r).map Reloc.Resolved.home with
  | some (.image a) => some a.toNat
  | _ => none

/-- Where dyld finds a name of another image. -/
def supplier (p : Provider) : Source :=
  match p.origin with
  | .library k => .library ((l.job.linked[k]?).elim "" (·.library.installName))
  | .main => .main
  | .flat => .flat
  | .self => .self
  | .weak => .weak

/-- An address of this image as a pointer holds it. C++ sets the top bit of some, and any program may put a tag there. -/
def here (address : Int) : Word :=
  let n := (address%2^64).toNat
  .here (n%2^56) (n/2^56)

/-- The ways to make dyld store the address of a symbol plus an addend. A definition that images share comes from the
search through all of them. Older systems have to be told of the one to use otherwise as well. -/
def asks (im : Image) (base : Nat) (r : Referent) (addend : Int) (via : Option String := none) : List Words :=
  match r, l.job.resolved.home r with
  | .global name, .outside p =>
    let plain := Word.name (l.supplier p) name addend (l.optional name)
    let weak := Word.name .weak name addend (l.optional name)
    if p.weak then [[(0,weak)],[(0,plain),(1,.name .weak name addend false)]] else [[(0,plain)]]
  | _, _ => match l.address im base r with
    | none => []
    | some a =>
      let own := here (a+addend)
      match r, l.shared r via with
      | .global name, true =>
        let name := via.getD name
        [[(0,.name .weak name addend false)],[(0,own),(1,.name .weak name addend false)]]
      | _, _ => [[(0,own)]]

/-- A pointer whose symbol dyld looks up at the first call. Until then it leads to code that asks for that. -/
def late (r : Referent) : Words → Bool
  | [(0,.here ..),(2,w)] => match r, l.job.resolved.home r with
    | .global name, .outside p => w == .name (l.supplier p) name 0 (l.optional name) && !p.weak
    | _, _ => false
  | _ => false

/-- A cell holds what a symbol means: its address, or the number that an absolute symbol stands for. -/
def Cell (x : Seen) (im : Image) (r : Referent) (a : Nat) (via : Option String := none) : Prop :=
  x.cells a = true ∧ match l.job.resolved.home r with
    | .absolute v => x.words a = [] ∧ x.number a 8 = some (v%2^64)
    | _ => x.words a ∈ l.asks im x.view.base r 0 via

instance (x : Seen) (im : Image) (r : Referent) (a : Nat) (via) : Decidable (l.Cell x im r a via) := by
  unfold Cell; split <;> infer_instance

/-- The same for the cell of a stub, which can be a lazy one. -/
def Late (x : Seen) (im : Image) (r : Referent) (a : Nat) (via : Option String := none) : Prop :=
  l.Cell x im r a via ∨ x.cells a = true ∧ l.late r (x.words a) = true

instance (x : Seen) (im : Image) (r : Referent) (a : Nat) (via) : Decidable (l.Late x im r a via) := inferInstanceAs (Decidable (_ ∨ _))

/-- Where a single arm64 `b` goes. -/
def jump (x : Seen) (a : Nat) : Option Nat := do
  guard (x.view.arch ≠ .x64)
  let w ← x.number a 4
  guard (w &&& 0xfc000000 = 0x14000000)
  let t ← Reloc.Form.branch.read w a
  if 0 ≤ t then some t.toNat else none

/-- A call of an address arrives at the symbol: directly unless dyld may replace the definition,
through a stub that jumps to the address in a cell, or after a thunk. -/
def Leads (x : Seen) (im : Image) (r : Referent) (hops a : Nat) (via : Option String := none) : Prop :=
  match hops, a with
  | 0, _ => False
  | hops+1, a =>
    (l.address im x.view.base r = some a ∧ l.shared r via = false) ∨
    (∃ at_ ∈ x.view.position a 6, ∃ c ∈ stubSlot x.bytes x.view.arch a at_, c.2 = none ∧ l.Late x im r c.1 via) ∨
    (∃ at_ ∈ x.view.position a Layout.thunkSize, ∃ t ∈ Thunks.target x.bytes a at_, x.view.arch ≠ .x64 ∧ Leads x im r hops t via) ∨
    (∃ t ∈ jump x a, Leads x im r hops t via)

instance decLeads (x : Seen) (im : Image) (r : Referent) (via : Option String) : ∀ n a, Decidable (l.Leads x im r n a via)
  | 0, _ => .isFalse id
  | n+1, a =>
    have := decLeads x im r via n
    by unfold Leads; exact inferInstance

/-- What a choice has to be for the symbol of a fixup. -/
structure Choice.Fits (l : Link) (x : Seen) (im : Image) (r : Referent) (via : Option String) (call : Bool) (c : Choice) : Prop where
  slot : ∀ a ∈ c.slot, l.Cell x im r a via
  thread : ∀ a ∈ c.thread, l.Cell x im r a via
  stub : ∀ a ∈ c.stub, l.Leads x im r 3 a via
  /-- A call of a definition that dyld may replace has to ask for the one in use. -/
  asks : call = true → l.shared r via = true → c.stub.isSome = true

instance (x : Seen) (im : Image) (r : Referent) (via) (call : Bool) (c : Choice) : Decidable (Choice.Fits l x im r via call c) :=
  decidable_of_iff (_ ∧ _ ∧ _ ∧ _) ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩,fun h => ⟨h.slot,h.thread,h.stub,h.asks⟩⟩

end Link

/-! ## Contents of a piece -/

namespace Link
variable (l : Link)

/-- The alias that a choice is about. -/
def aliased (c : Choice) (file i : Nat) : Option String := if c.renamed then l.via file i else none

/-- Where everything went, for a field with this choice, so far `behind` the symbol that it is counted from. -/
def context (x : Seen) (im : Image) (file : Nat) (c : Choice) (behind : Nat) : Reloc.Context where
  arch := l.job.arch
  symbol := fun i => l.resolve im x.view.base c (l.job.resolved.referent file i) (l.aliased c file i)
  start := fun k => ((l.files[file]?).bind (·.sections[k]?)).elim 0 (Int.ofNat ·.address)
  inside := fun k a => if a < 0 then none else
    ((l.pieces.locate l.job.resolved file k a.toNat).bind im.spot).map Int.ofNat
  apart := fun i addend => (l.pieces.apart l.job.resolved file i behind addend).bind fun (k,offset) => (im.at k).map (·+offset)

/-- What a field has to hold in a piece at an address. -/
def field (x : Seen) (im : Image) (p : Piece) (file a : Nat) (q : Fixup) (c : Choice) : Result Reloc.Output :=
  Reloc.apply (l.context x im file c (p.behind l.files[file]! q))
    { address := a+q.offset, source := p.address+q.offset, template := if p.flags%256 == 0x13 then x.template else none } q p.data

/-- What dyld has to be asked for at a field. `none` if it is not a pointer. -/
def wanted (im : Image) (base file : Nat) : Reloc.Output → Option (List Words)
  | .store _ => none
  | .pointer p => match p.to with
    | .here a => some [[(0,here a)]]
    | .bound i addend =>
      let r := l.job.resolved.referent file i
      some (l.asks im base r addend ++ if (l.via file i).isSome then l.asks im base r addend (l.via file i) else [])

/-- The symbol of a fixup that is not a difference. -/
def symbolOf (q : Fixup) : Option Nat :=
  match q.target, q.kind.minus with
  | .symbol i, none => some i
  | _, _ => none

/-- Whether a fixup is for the place where a call goes. -/
def calls (q : Fixup) : Bool := ((Reloc.rule l.job.arch q.kind).map (·.reach)) = some .call

/-- The pieces that a field refers to. -/
def leadsTo (p : Piece) (file : Nat) (q : Fixup) : List Nat :=
  (ends l.files[file]! q (p.address+q.offset) ((CoreLink.field p.data q.offset q.kind.width).toOption.getD 0)).filterMap fun e =>
    (l.pieces.reach l.job.resolved file (p.behind l.files[file]! q) e).map (·.1)

/-- What the fields of a piece at an address have to hold. -/
def outputs (x : Seen) (im : Image) (i a : Nat) : Result (List Reloc.Output) :=
  let p := l.pieces.all[i]!
  match p.file with
  | none => if p.fixups.isEmpty then .ok [] else .error "a common symbol with relocations"
  | some file => p.fixups.toList.zipIdx.mapM fun (q,k) =>
    label s!"field at {q.offset}" (l.field x im p file a q (im.choice i k))

end Link

/-- The numbers that the outputs of fields store, by offsets in the piece. -/
def patches (outs : List Reloc.Output) : List Reloc.Patch :=
  outs.flatMap fun | .store ps => ps | .pointer _ => []

/-- The offsets of the pointers that dyld fills in. -/
def filled (outs : List Reloc.Output) : List Nat :=
  outs.filterMap fun | .store _ => none | .pointer p => some p.offset

/-- The bytes of a piece with all numbers in place. -/
def patched (data : ByteArray) (outs : List Reloc.Output) : Result ByteArray :=
  (patches outs).foldlM (init := data) fun d p => Patch.put d p.offset (le p.width p.value)

/-! ### Optimization hints

A hint names two or three arm64 instructions that make one address and may access it. A linker can replace them by others with
the same effect, such as `adrp; add` by `adr; nop`. `run` says what the effect is. -/

/-- What is known of a register: a number, or that plus what memory holds at an address. -/
structure Value where
  loaded : Option Int := none
  offset : Int
  deriving DecidableEq, Repr, Inhabited

/-- What the instructions of a hint achieve. Registers of the other bank count from 32. -/
inductive Effect where
  | value (register : Nat) (value : Value)
  /-- A load or store, by its opcode for an address in a register. A store also says what is known of the value. -/
  | access (code register : Nat) (address : Value) (stored : Option Value)
  /-- A load or store in another addressing mode, and what is known of the registers that its fields may name. -/
  | through (word : Nat) (registers : List (Option Value))
  deriving DecidableEq, Repr, Inhabited

structure Registers where
  known : List (Nat × Value) := []
  last : Option Effect := none

def Registers.set (s : Registers) (r : Nat) (v : Value) : Registers := ⟨(r,v) :: s.known,some (.value r v)⟩

/-- `ldr` with an address relative to its own, as the same load through a register. -/
def literal (w : Nat) : Option Nat :=
  [(0x18000000,0xb9400000),(0x58000000,0xf9400000),(0x98000000,0xb9800000),(0x1c000000,0xbd400000),(0x5c000000,0xfd400000),
    (0x9c000000,0x3dc00000)].lookup (w &&& 0xff000000)

/-- One access. `cell` knows cells that hold an address of this image. -/
def Registers.touch (s : Registers) (cell : Nat → Option Int) (code register : Nat) (a : Value) : Registers :=
  -- The opcode's lower bit says load, or its upper one for loads that extend the sign. Of vectors, the upper one makes 16 bytes.
  let load := code &&& 0x00400000 != 0 || code &&& 0x04800000 == 0x00800000
  let register := if code &&& 0x04000000 != 0 then register+32 else register
  if code = 0xf9400000 ∧ a.loaded = none then
    match if 0 ≤ a.offset then cell a.offset.toNat else none with
    | some t => s.set register ⟨none,t⟩
    | none => ⟨(register,⟨some a.offset,0⟩) :: s.known,some (.access code register a none)⟩
  else if load then ⟨s.known.filter (·.1 != register),some (.access code register a none)⟩
  else ⟨s.known,some (.access code register a (s.known.lookup register))⟩

/-- An access in another addressing mode. -/
def Registers.through (s : Registers) (w : Nat) : Registers :=
  ⟨[],some (.through w ([w%32,w/32%32,Image.bits w 10 5,Image.bits w 16 5].map fun r => s.known.lookup r))⟩

/-- One instruction at an address. -/
def Registers.step (cell : Nat → Option Int) (s : Registers) (at_ w : Nat) : Option Registers :=
  let d := w%32
  let n := w/32%32
  if w = 0xd503201f then some s
  -- Register 31 is the stack pointer or zero.
  else if w &&& 0x9f000000 = 0x90000000 then if d = 31 then none else (Reloc.Form.page.read w at_).map fun a => s.set d ⟨none,a⟩
  else if w &&& 0x9f000000 = 0x10000000 then
    if d = 31 then none else some (s.set d ⟨none,at_+extend 21 (4*Image.bits w 5 19+Image.bits w 29 2)⟩)
  else if w &&& 0xffc00000 = 0x91000000 then do
    let a ← s.known.lookup n
    if d = 31 then none else some (s.set d { a with offset := a.offset+Image.bits w 10 12 })
  else if w &&& 0x3b000000 = 0x39000000 then do
    let a ← s.known.lookup n
    match Reloc.scale (BitVec.ofNat 32 w) with
    | some scale => return s.touch cell (w &&& 0xffc00000) d { a with offset := a.offset+2^scale*Image.bits w 10 12 }
    | none => return s.through w
  else if w &&& 0x3b000000 = 0x38000000 then some (s.through w)
  else do return s.touch cell (← literal w) d ⟨none,at_+4*extend 19 (Image.bits w 5 19)⟩

/-- The effect of the last of some instructions, given with their addresses. -/
def run (cell : Nat → Option Int) (code : List (Nat × Nat)) : Option Effect :=
  (code.foldlM (init := ({} : Registers)) fun (s : Registers) (x : Nat × Nat) => s.step cell x.1 x.2).bind (·.last)

/-- LOH_ARM64_ADRP_ADRP: the second instruction makes the page that the register holds already. -/
def isPages (h : Nat × List Nat) : Bool := h.1 == 1

/-- A group of instructions, by their offsets in a piece at `a`, is as it would be or has the same effect. -/
def Alike (cell : Nat → Option Int) (a : Nat) (want now : Nat → Nat) (group : List Nat) : Prop :=
  (∀ o ∈ group, now o = want o) ∨ (run cell (group.map fun o => (a+o,now o))).isSome = true ∧
    run cell (group.map fun o => (a+o,now o)) = run cell (group.map fun o => (a+o,want o))

instance (cell) (a) (want now) (group) : Decidable (Alike cell a want now group) := inferInstanceAs (Decidable (_ ∨ _))

/-- The words before instructions were skipped. -/
def before (skipped : List (Nat × Nat)) (have_ : Nat → Nat) (o : Nat) : Nat := (skipped.lookup o).getD (have_ o)

/-- The instruction at `o` makes the page that the one at `first` has left in the same register. -/
def Repeats (a : Nat) (now : Nat → Nat) (o first : Nat) : Prop :=
  first < o ∧ now first &&& 0x9f000000 = 0x90000000 ∧ now o &&& 0x9f000000 = 0x90000000 ∧
    now first%32 = now o%32 ∧ Reloc.Form.page.read (now first) (a+first : Nat) = Reloc.Form.page.read (now o) (a+o : Nat)

instance (a) (now) (o first) : Decidable (Repeats a now o first) := inferInstanceAs (Decidable (_ ∧ _))

/-- A hint about pages allows that. The first instruction can be left out as well, if an earlier one makes its page. -/
def Skips (hints : List (Nat × List Nat)) (a : Nat) (now have_ : Nat → Nat) (o : Nat) : Prop :=
  have_ o = 0xd503201f ∧ ∃ h ∈ hints, isPages h = true ∧ h.2.getLast? = some o ∧ ∃ first ∈ h.2, Repeats a now o first

instance (hints) (a) (now have_) (o) : Decidable (Skips hints a now have_ o) := inferInstanceAs (Decidable (_ ∧ _))

/-- The words of a piece at `a` that hints let a linker change. `want` is what they would be otherwise. -/
structure Loosened (cell : Nat → Option Int) (hints : List (Nat × List Nat)) (a : Nat) (want have_ : Nat → Nat)
    (skipped : List (Nat × Nat)) : Prop where
  /-- Before that, each group had its effect. -/
  groups : ∀ h ∈ hints, isPages h = false → Alike cell a want (before skipped have_) h.2
  others : ∀ h ∈ hints, ∀ o ∈ h.2, (hints.any fun g => !isPages g && g.2.contains o) = false → before skipped have_ o = want o
  skips : ∀ s ∈ skipped, Skips hints a (before skipped have_) have_ s.1

instance (cell) (hints) (a) (want have_) (skipped) : Decidable (Loosened cell hints a want have_ skipped) :=
  decidable_of_iff (_ ∧ _ ∧ _) ⟨fun h => ⟨h.1,h.2.1,h.2.2⟩,fun h => ⟨h.groups,h.others,h.skips⟩⟩

namespace Link
variable (l : Link)

/-- The address in a cell, if it is one of this image that dyld only moves with it. -/
def fixed (x : Seen) (a : Nat) : Option Int :=
  if x.cells a then match x.words a with
    | [(0,.here t 0)] => some t
    | _ => none
  else none

/-- **Cells.** What each field uses belongs to its symbol, and what it refers to is there. -/
def Cells (x : Seen) (im : Image) : Prop :=
  ∀ i a, im.at i = some a → let p := l.pieces.all[i]!
    ∀ file ∈ p.file, ∀ y ∈ p.fixups.toList.zipIdx, (∀ t ∈ l.leadsTo p file y.1, (im.at t).isSome = true) ∧
      ∀ s ∈ symbolOf y.1, let c := im.choice i y.2
        Choice.Fits l x im (l.job.resolved.referent file s) (l.aliased c file s) (l.calls y.1) c

/-- **Fields.** Each relocation can be carried out. `outputs` says what then has to be in the field. -/
def Fields (x : Seen) (im : Image) : Prop := ∀ i a, im.at i = some a → ∃ outs, l.outputs x im i a = .ok outs

/-- dyld fills in the pointers of a piece, and changes nothing else in it. -/
structure Filled (x : Seen) (im : Image) (p : Piece) (a : Nat) (outs : List Reloc.Output) : Prop where
  pointers : ∀ y ∈ p.fixups.toList.zip outs, ∀ file ∈ p.file, ∀ ws ∈ l.wanted im x.view.base file y.2, x.words (a+y.1.offset) ∈ ws
  alone : ∀ q ∈ x.view.pointers.toList, a < q.address+8 → q.address < a+p.size → ∃ o ∈ filled outs, q.address = a+o

/-- Functions that run at load, or for type 10 at exit, as the inputs order them. -/
def runs (type : Nat) : List (Piece × Nat × Fixup) :=
  l.pieces.all.toList.flatMap fun p => match p.file with
    | some file => if p.flags%256 == type && !l.job.lost p then
        (p.fixups.toList.mergeSort fun a b => a.offset ≤ b.offset).map (p,file,·) else []
    | none => []

/-- The names that kept pieces, initializers and the unwind records of functions refer to, and that of a program's entry point. -/
def uses (im : Image) : List String :=
  let name (r : Referent) : Option String := match r with
    | .global name => some name
    | .own .. => none
  ((List.range l.pieces.all.size).flatMap fun i => if (im.at i).isNone then [] else
    let p := l.pieces.all[i]!
    p.file.toList.flatMap fun file => p.fixups.toList.flatMap fun q => (q.target :: q.kind.minus.toList).flatMap fun
      | .symbol k => (name (l.job.resolved.referent file k)).toList ++ (l.via file k).toList
      | _ => []) ++
  ((l.runs 9 ++ l.runs 0xa).flatMap fun f => match f.2.2.target with
    | .symbol k => (name (l.job.resolved.referent f.2.1 k)).toList ++ (l.via f.2.1 k).toList
    | _ => []) ++
  (l.pieces.functions.toList.filterMap fun f => f.personality.bind name) ++
  if l.job.options.kind = .program then (name (l.job.resolved.named l.job.options.entry)).toList else []

/-- **Pointers.** dyld is asked for the addresses that the fields need. -/
structure Pointers (x : Seen) (im : Image) : Prop where
  /-- In each piece it fills in those, and nothing else. -/
  pieces : ∀ i a outs, im.at i = some a → l.outputs x im i a = .ok outs → l.Filled x im l.pieces.all[i]! a outs
  /-- Without a name that it needs at the start, dyld ends the program. So something has to use that name. Pointers that dyld
  fills in at the first call need its function for that. -/
  used : ∀ q ∈ x.view.pointers.toList, ∀ o name addend, q.word = .bind o name addend false → q.stage.rank ≠ 1 →
    name ∈ l.uses im ∨ name = "dyld_stub_binder" ∧ ∃ p ∈ x.view.pointers.toList, p.stage.rank = 2

/-- Memory from `a` holds the bytes `d`, or zeros if there are none. -/
def Holds (x : Seen) (i a : Nat) (outs : List Reloc.Output) (d : ByteArray) : Prop :=
  let p := l.pieces.all[i]!
  p.size = 0 ∨
    (d.size = p.size ∧ ∃ at_ ∈ x.view.position a p.size,
      let hints := (l.hints[i]?).getD []
      -- Pointers to fill in, and words that hints are about, are left out here.
      let free := (filled outs).map (·,8) ++ (hints.flatMap (·.2)).map (·,4)
      (Patch.wipe (x.bytes.extract at_ (at_+p.size)) free).data = (Patch.wipe d free).data) ∨
    (d.size = 0 ∧ ((∃ s ∈ x.view.sections.toList, s.zero = true ∧ s.address ≤ a ∧ a+p.size ≤ s.address+s.size) ∨
      ∃ at_ ∈ x.view.position a p.size, zeros x.bytes at_ p.size = true))

/-- **Bytes.** Each piece is there, with its fields filled in. -/
def Bytes (x : Seen) (im : Image) : Prop :=
  ∀ i a outs, im.at i = some a → l.outputs x im i a = .ok outs →
    ∃ d, patched l.pieces.all[i]!.data outs = .ok d ∧ l.Holds x i a outs d

/-- **Hints.** Instructions that a linker may optimize are as the fields say, or do the same. -/
def Hinted (x : Seen) (im : Image) : Prop :=
  ∀ i a outs d at_, im.at i = some a → l.outputs x im i a = .ok outs → patched l.pieces.all[i]!.data outs = .ok d →
    x.view.position a l.pieces.all[i]!.size = some at_ →
      Loosened (fixed x) ((l.hints[i]?).getD []) a (fun o => Relr.Elf.number d o 4) (fun o => Relr.Elf.number x.bytes (at_+o) 4)
        ((im.skipped[i]?).getD [])

end Link

/-! ## What stays -/

/-- Constants of which one copy is enough: strings, numbers, references to selectors and `CFString`s. -/
def constant (p : Piece) : Bool := [2,3,4,5,0xe].contains (p.flags%256) || p.name == "__cfstring"

/-- Pointers to functions that run at load. A linker can write them in another way, so `Starting` is about these. -/
def isStart (p : Piece) : Bool := p.flags%256 == 9

namespace Link
variable (l : Link)

/-- The pieces that the unwinder needs for a function. -/
def handlers (f : Function) : List Nat :=
  (f.lsda.map (·.1)).toList ++ ((f.personality.bind fun r => l.pieces.of l.job.resolved (l.job.resolved.home r)).map (·.1)).toList

/-- Whether a piece has to stay although nothing refers to it. -/
def root (p : Piece) : Bool := l.job.root p && !constant p && !isStart p && p.size != 0

/-- **Liveness.** `kept` has what the program needs. It can have more. -/
structure Keeps (kept : Nat → Prop) : Prop where
  known : ∀ i, kept i → i < l.pieces.all.size
  asked : ∀ i ∈ l.job.asked l.pieces, kept i
  roots : ∀ i < l.pieces.all.size, l.root l.pieces.all[i]! = true → kept i
  /-- What the fields of kept pieces refer to. -/
  fields : ∀ i, kept i → ∀ file ∈ l.pieces.all[i]!.file, ∀ q ∈ l.pieces.all[i]!.fixups.toList, ∀ t ∈ l.leadsTo l.pieces.all[i]! file q, kept t
  /-- The personality and exception table of a kept function. -/
  unwinds : ∀ f ∈ l.pieces.functions, f.length ≠ 0 → kept f.piece → ∀ t ∈ l.handlers f, kept t
  /-- S_ATTR_LIVE_SUPPORT: such a piece stays if something that it refers to does. -/
  supports : ∀ i < l.pieces.all.size, let p := l.pieces.all[i]!
    p.flags &&& 0x8000000 ≠ 0 → p.isFrame = false → l.job.lost p = false →
      ∀ t ∈ l.job.targets l.pieces p, kept t → kept i

/-! ## Addresses -/

/-- Compilers and linkers have given some sections different names, and newer systems protect constants. `none` stands for any
name. -/
def names (p : Piece) : List (String × String) :=
  let type := p.flags%256
  let same := match p.segment, p.name with
    | "__TEXT","__textcoal_nt" | "__TEXT","__StaticInit" => [("__TEXT","__text")]
    | "__TEXT","__const_coal" => [("__TEXT","__const")]
    | "__DATA","__datacoal_nt" => [("__DATA","__data")]
    | "__DATA","__bss" | "__DATA","__common" => [("__DATA","__bss"),("__DATA","__common")]
    | _, _ => []
  let kinds := if type == 2 then [("__TEXT","__cstring")]
    else if [3,4,0xe].contains type then [("__TEXT","__literals"),("__TEXT","__const")]
    else if type == 6 then [("__DATA","__got"),("__DATA_CONST","__got"),("__DATA","__nl_symbol_ptr")] else []
  let all := (p.segment,p.name) :: same ++ kinds
  all ++ (all.filter (·.1 == "__DATA")).map fun n => ("__DATA_CONST",n.2)

/-- What matters of a section's type: zeros, functions to run at load and at exit, and the three kinds of thread-local sections. -/
def kindOf (flags : Nat) : Nat := if [9,0xa,0x11,0x12,0x13].contains (flags%256) then flags%256 else 0

/-- What the address of a piece has to have in common with the one in its file. A string in the middle of an aligned section is only
known to be aligned as far as its offset there. -/
def seat (p : Piece) : Nat := if p.flags%256 == 2 then Nat.gcd p.start (max p.align 1) else max p.align 1

/-- A piece at an address is in a section for it. -/
structure Placed (sections : List OutputSection) (p : Piece) (a : Nat) : Prop where
  aligned : a%seat p = p.start%seat p
  inside : ∃ s ∈ sections, s.address ≤ a ∧ a+p.size ≤ s.address+s.size ∧ (s.segment,s.name) ∈ names p ∧
    (kindOf s.flags = kindOf p.flags ∨ p.size = 0) ∧ (p.flags &&& 0x80000400 ≠ 0 → s.code = true)

/-- Whether a piece may have bytes in common with others: constants, and functions whose address nobody can tell. Each still has to be right. -/
def shares (i : Nat) : Bool := constant l.pieces.all[i]! || l.unseen.contains i

/-- Whether two pieces may be at these addresses. -/
def May (i j a c : Nat) : Prop :=
  Apart a l.pieces.all[i]!.size c l.pieces.all[j]!.size ∨ l.shares i = true ∧ l.shares j = true

/-- **Addresses.** Exactly the kept pieces have one, in a section for them and apart from each other. -/
structure Places (kept : Nat → Prop) (sections : List OutputSection) (im : Image) : Prop where
  all : ∀ i, (im.at i).isSome = true ↔ kept i
  placed : ∀ i a, im.at i = some a → Placed sections l.pieces.all[i]! a
  apart : ∀ i j a c, im.at i = some a → im.at j = some c → i ≠ j → l.May i j a c

/-! ## Startup -/

/-- What dyld calls at load, or for type 10 at exit, in order. -/
def called (x : Seen) (type : Nat) : List Words :=
  (if type == 9 then x.view.initializers.toList.map fun a => [(0,Word.here a 0)] else []) ++
    (x.view.sections.toList.filter (·.type == type)).flatMap fun s =>
      (List.range (s.size/8)).map fun k => x.words (s.address+8*k)

/-- The words that ask for the function of an initializer. -/
def starts (x : Seen) (im : Image) (f : Piece × Nat × Fixup) : List Words :=
  [false,true].flatMap fun renamed => match l.field x im f.1 f.2.1 0 f.2.2 { renamed } with
    | .ok out => (l.wanted im x.view.base f.2.1 out).getD []
    | .error _ => []

/-- `__init_offsets` can't ask dyld for a name. If another image's definition may replace the function, its entry leads there like a call. -/
def Through (x : Seen) (im : Image) (f : Piece × Nat × Fixup) : Words → Prop
  | [(0,.here a 0)] => f.2.2.addend = 0 ∧ (CoreLink.field f.1.data f.2.2.offset 8).toOption = some 0 ∧
      ∃ k ∈ symbolOf f.2.2, l.Leads x im (l.job.resolved.referent f.2.1 k) 3 a
  | _ => False

instance (x : Seen) (im : Image) (f : Piece × Nat × Fixup) (ws : Words) : Decidable (l.Through x im f ws) := by
  unfold Through; split <;> infer_instance

/-- Two lists agree member by member. -/
def Along (r : α → β → Prop) : List α → List β → Prop
  | [], [] => True
  | a :: as, b :: bs => r a b ∧ Along r as bs
  | _, _ => False

instance decAlong (r : α → β → Prop) [∀ a b, Decidable (r a b)] : ∀ as bs, Decidable (Along r as bs)
  | [], [] => .isTrue trivial
  | _ :: as, _ :: bs => have := decAlong r as bs; inferInstanceAs (Decidable (_ ∧ _))
  | [], _ :: _ | _ :: _, [] => .isFalse id

/-- Where a program starts is the definition of its entry point, or leads there. Its own definition will do even if it is weak, as in Apple's linkers. -/
def Enters (x : Seen) (im : Image) (r : Referent) (a : Nat) : Prop := l.address im x.view.base r = some a ∨ l.Leads x im r 3 a

instance (x : Seen) (im : Image) (r : Referent) (a : Nat) : Decidable (l.Enters x im r a) := inferInstanceAs (Decidable (_ ∨ _))

/-- **Startup.** The program starts where the command says, and its initializers run in order, once each. -/
structure Starting (x : Seen) (im : Image) : Prop where
  entry : match x.view.entry with
    | none => l.job.options.kind ≠ .program
    | some (.main a stack) => l.job.options.kind = .program ∧ stack = l.job.options.stack ∧
      l.Enters x im (l.job.resolved.named l.job.options.entry) a
    | some (.thread _) => False
  begins : Along (fun f ws => ws ∈ l.starts x im f ∨ l.Through x im f ws) (l.runs 9) (called x 9)
  ends : Along (fun f ws => ws ∈ l.starts x im f) (l.runs 0xa) (called x 0xa)

/-! ## Names for other images -/

/-- What another image finds under a global name of this one. -/
def offer (x : Seen) (im : Image) (g : Global Claim) : Option Export := do
  let c ← g.chosen
  let r := l.job.resolved.named g.name
  -- An alias is as weak as its target.
  let weak := (l.job.resolved.chosen (l.job.resolved.follow g.name)).any (·.claim.weak)
  let resolver := do
    let d ← l.job.resolved.chosen (l.job.resolved.follow g.name)
    let (_,function) ← (← l.files[d.file]?).resolvers.find? (·.1 == d.symbol)
    l.address im x.view.base (.own d.file function)
  match (l.resolve im x.view.base {} r).map fun (d : Reloc.Resolved) => (d.home,d.descriptor) with
  | some (.constant v,_) => some ⟨g.name,.absolute v.toNat,weak⟩
  | some (.image a,thread) => some ⟨g.name,match resolver with
      | some f => .resolver a.toNat f
      | none => if thread then .threadLocal a.toNat else .regular a.toNat,weak⟩
  | _ => let _ := c; none

/-- Whether an export is the one offered. No image can replace a number, so that one needs no mark for a weak definition. -/
def Same (o e : Export) : Prop := e = o ∨ (o.target matches .absolute _) = true ∧ e = { o with weak := false }

instance (o e : Export) : Decidable (Same o e) := inferInstanceAs (Decidable (_ ∨ _))

/-- The same for a name that this image passes on. -/
def passes (x : Seen) (e : Export) : Prop :=
  match e.target with
  | .reexport k name _ => ∃ r ∈ l.job.reexports, r.1 = e.name ∧ name = r.2.1 ∧ source x.view (.library k) = l.supplier r.2.2
  | _ => False

instance decPasses (x : Seen) (e : Export) : Decidable (l.passes x e) := by unfold passes; split <;> infer_instance

/-- The name of the Mach header in a program, which linkers define. -/
def headerName : String := "__mh_execute_header"

/-- Whether an export leads to another library. -/
def isPassed (e : Export) : Bool := e.target matches .reexport ..

/-- Whether a program with `-dead_strip` can do without a number, since neither its code nor the command uses the name. -/
def idle (im : Image) (name : String) : Bool :=
  let r := l.job.resolved
  l.job.options.collect && !l.job.keeps && !(l.uses im).contains name && !((Job.roots l.job.options).map r.follow).contains name &&
    (r.aliased name).isNone && (r.chosen name).any fun c => ((l.files[c.file]?).bind (·.symbols[c.symbol]?)).any (!Job.pinned ·)

/-- **Exports.** Other images find the names that the command says, and what these mean here. -/
structure Exports (x : Seen) (im : Image) : Prop where
  /-- Nothing looks for names that Rust makes up in a program. A weak definition may still replace those of other images, but not if
  it is a number. -/
  offered : ∀ g ∈ l.job.resolved.table.globals.toList, l.job.visible g.name = true → ∀ e ∈ l.offer x im g,
    (∃ f ∈ x.view.exports.toList, f.name = e.name) ∨ x.view.kind = 2 ∧ (e.weak = false ∨ (e.target matches .absolute _) = true) ∧ View.mangled e.name = true ∨
      (e.target matches .absolute _) = true ∧ l.idle im g.name = true
  true_ : ∀ e ∈ x.view.exports.toList, l.passes x e ∨
    (e.name = headerName ∧ x.view.kind = 2 ∧ e.target = .regular x.view.base) ∨
    ∃ g ∈ l.job.resolved.table.find? e.name, l.job.perhaps g.name = true ∧ ∃ o ∈ l.offer x im g, Same o e
  passed : ∀ r ∈ l.job.reexports, ∃ e ∈ x.view.exports.toList, e.name = r.1
  /-- dyld learns which definitions here replace a library's weak ones. -/
  replaces : ∀ e ∈ x.view.exports.toList, e.weak = false → isPassed e = false →
    (l.job.resolved.offered[e.name]?).any (·.provider.weak) = true → Image.bit x.view.flags 15 = true ∧
      (x.view.tables.toList.any (·.name == "chained fixups") = true ∨ e.name ∈ x.view.strong)

/-! ## Unwinding -/

/-- A longer unwind record ends in instructions that do nothing (DW_CFA_nop). Linkers fill gaps with them. -/
def Padded (program found : ByteArray) : Prop :=
  program.size ≤ found.size ∧ found.extract 0 program.size = program ∧ zeros found program.size (found.size-program.size) = true

instance (p q : ByteArray) : Decidable (Padded p q) := inferInstanceAs (Decidable (_ ∧ _))

/-- The unwinder finds in row `r` what the inputs say of a function at `start`. -/
structure Unwinds (x : Seen) (im : Image) (f : Function) (start : Nat) (r : Runtime.Compact.Row) : Prop where
  covers : r.found.start ≤ start ∧ start+f.length ≤ r.stop
  rule : match f.frame with
    | none => r.found.encoding%2^28 = f.encoding ∧ r.found.program = none
    | some (_,program) => ∃ found ∈ r.found.program, Padded program found
  personality : match f.personality, r.found.personality with
    | none, none => True
    | some s, some a => l.Cell x im s a
    | _, _ => False
  lsda : r.found.lsda = f.lsda.bind im.spot
  there : ∀ t ∈ l.handlers f, (im.at t).isSome = true
  /-- Exception tables, unwind programs and x86-64's UNWIND_X86_64_MODE_STACK_IND count from the start of the function. -/
  start : f.lsda.isSome = true ∨ f.frame.isSome = true ∨ l.job.arch = .x64 ∧ f.encoding/2^24%16 = 3 → r.found.start = start

/-- **Unwinding.** The unwinder finds the record of each function. -/
def Unwinding (x : Seen) (im : Image) : Prop :=
  ∀ f ∈ l.pieces.functions, f.length ≠ 0 → ∀ start ∈ im.spot (f.piece,f.offset), ∃ r ∈ x.rows, l.Unwinds x im f start r

/-! ## What the command says about the image -/

/-- The platforms that an image can say it is for. Old simulators run Intel code, and images for them name the device instead: before
LC_BUILD_VERSION, only the processor told them apart. -/
def _root_.MachoLink.Job.platforms (j : Job) : List Platform :=
  j.platform :: match j.arch, [(7,2,0xd0000),(8,3,0xd0000),(9,4,0x60000)].lookup j.platform.id with
    | .x64, some (device,first) => if j.platform.minimum < first then [{ j.platform with id := device }] else []
    | _, _ => []

/-- **Header.** The image is of the kind that the command asks for. -/
structure Asked (x : Seen) : Prop where
  arch : x.view.arch = l.job.arch
  kind : x.view.kind = l.job.options.kind.code
  platforms : ∃ p ∈ l.job.platforms, x.view.platforms = [p]
  loader : x.view.loader = if l.job.options.kind = .program then some "/usr/lib/dyld" else none
  install : x.view.install = if l.job.options.kind = .library then
      some ⟨named (l.job.options.install.getD l.job.options.output),.regular,l.job.options.current,l.job.options.compatibility⟩ else none
  runpaths : x.view.runpaths = l.job.options.runpaths.map named
  open_ : x.view.umbrella = none ∧ x.view.clients = []
  /-- MH_PIE, and MH_TWOLEVEL: dyld looks for a name in the library that has it. -/
  flags : (l.job.options.kind = .program → Image.bit x.view.flags 21 = true) ∧ Image.bit x.view.flags 7 = true ∧
    Image.bit x.view.flags 22 = l.job.options.strippable
  /-- Newer systems refuse images without a UUID. -/
  uuid : x.view.uuid.isSome = true
  signed : x.runtime.signature.isSome = l.job.signed

/-- Whether a library has to be loaded even if nothing uses it. -/
def loads (y : Linked) : Bool :=
  y.loading == .reexport || !(y.implicit || y.library.deadStrippable || l.job.options.collectLibraries)

/-- Whether some file refers to a name of the library that the program can't start without, though that reference may be in code that nothing uses. -/
def insists (y : Linked) : Bool :=
  l.strict.any fun name => match l.job.resolved.home (.global name) with
    | .outside ⟨.library k,_,_⟩ => (l.job.linked[k]?).any (·.library.installName == y.library.installName)
    | _ => false

/-- **Libraries.** dyld loads those of the command, in its order. -/
structure Libraries (x : Seen) : Prop where
  known : ∀ d ∈ x.view.dependencies.toList, ∃ y ∈ l.job.linked.toList,
    d.installName = y.library.installName ∧ d.current = y.library.current ∧ d.compatibility = y.library.compatibility ∧
      (d.loading = y.loading ∨ y.loading = .regular ∧ d.loading = .weak)
  /-- The newer home of a name is not needed if the image uses the older one. -/
  needed : ∀ y ∈ l.job.linked.toList, l.loads y = true → ∃ d ∈ x.view.dependencies.toList, d.installName = y.library.installName ∨ d.installName ∈ y.older
  /-- A library may be missing exactly if every use of it can do without. Linkers also insist on one if only unused code can't. -/
  optional : ∀ y ∈ l.job.linked.toList, y.loading = .regular → ∀ k < x.view.dependencies.size,
    (x.view.dependencies[k]?.any fun d => d.installName == y.library.installName) = true →
    let uses := x.view.imports.filter (·.2.1 == .library k)
    uses = [] ∨ (uses.all (·.2.2) = (x.view.dependencies[k]?.any (·.loading == .weak))) ∨
      (x.view.dependencies[k]?.any (·.loading == .regular)) = true ∧ l.insists y = true
  /-- Nothing says how to order those that only objects ask for. -/
  order : ((x.view.dependencies.toList.map fun d => l.job.linked.toList.findIdx (·.library.installName == d.installName)).filter
    fun k => !(l.job.linked[k]?).any (·.implicit)).Pairwise (· < ·)

/-! ## The whole file -/

/-- **One choice of addresses accounts for the whole file.** -/
structure Explains (x : Seen) (im : Image) : Prop where
  chosen : l.Chosen
  keeps : l.Keeps fun i => (im.at i).isSome = true
  places : l.Places (fun i => (im.at i).isSome = true) x.view.sections.toList im
  cells : l.Cells x im
  fields : l.Fields x im
  pointers : l.Pointers x im
  bytes : l.Bytes x im
  hinted : l.Hinted x im
  unwinding : l.Unwinding x im
  starting : l.Starting x im
  exports : l.Exports x im
  asked : l.Asked x
  libraries : l.Libraries x

/-- **A right image**: dyld, the kernel and the unwinder can read it (`Facts` and `Valid`), and it is the program of the inputs. -/
def Right (b : ByteArray) : Prop :=
  ∃ v c im, Image.read b = .ok v ∧ MachoLink.Facts b v ∧
    Runtime.Contents.Valid c b (v.pointers.toList.filter (·.stage == .start)) ∧ l.Explains (seen b v c) im

end Link
end MachoLink.Meaning
