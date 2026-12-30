import PeLinkMeaningInput
import PeLinkAudit
import PeLinkRelocProofs
import PeLinkRuntime

/-! What a finished PE file must preserve of the files it was linked from.

A link puts each `Thing` that the program uses at some address. `Image` lists
those choices, and `Preserves` says that they are consistent: at the address of
each input section memory holds its contents, except in relocated fields, and
each of those holds what its relocation gives for the address of the thing that
its symbol means. The same goes for the entry point, exports, imports, exception
rows and thread-local storage. So wherever the system enters the file, it
finds the input program.

Nothing here depends on symbol tables or debug information in the file. Things that
nothing leads to may be missing or present. -/
namespace PeLink.Meaning
open CoreLink CoreLink.Patch PeLink.Link Relr
open Std

/-- Something that a relocated field can lead to. -/
inductive Thing where
  /-- A section of an object file. Tentative definitions have sections of their own. -/
  | part (file number : Nat)
  /-- The pointer that the loader, or the first call, sets to an imported address. It belongs
  to a record of an import library, with number 0, or to a section of an object file in one. -/
  | slot (file number : Nat)
  /-- A function of the linker that jumps to where the slot of a record points. -/
  | jump (file : Nat)
  /-- Defined by the linker. -/
  | made (name : String)
  deriving DecidableEq, Hashable, Repr, Inhabited

/-- The addresses that a link gave to things, relative to the image base. -/
structure Image where
  place : HashMap Thing Nat := {}
  /-- An incremental link that moves functions leaves jumps at their old
  addresses. The keys are a file, a section and an offset in it: a function in the section.
  Every pointer to the function uses the jump, so that all stay equal. -/
  routes : HashMap (Nat × Nat × Nat) Nat := {}
  /-- The list that MinGW's startup code works through: a slot, a field to
  correct by what the loader wrote to the slot, and the width in bits. -/
  corrections : List (Nat × Nat × Nat) := []
  deriving Inhabited

def Image.at (im : Image) (t : Thing) : Option Nat := im.place[t]?

/-- The address that references to a place in a thing use. -/
def Image.reach (im : Image) (t : Thing) (offset : Nat) : Option Nat :=
  (match t with
    | .part f n => im.routes[(f,n,offset)]?
    | _ => none) <|> (im.at t).map (·+offset)

/-! ## The finished file -/

/-- What identifies a resource. -/
structure ResourceKey where
  type : ResourceId
  name : ResourceId
  language : ResourceId
  deriving DecidableEq, Repr

structure Stocked where
  key : ResourceKey
  codePage : Nat
  data : List UInt8
  deriving DecidableEq

/-- The resources of a directory with their contents. -/
def _root_.PeLink.Memory.stock (m : Memory) (t : Resources) : Result (List Stocked) := do
  let all ← t.entries.mapM fun e => e.2.entries.mapM fun f => f.2.entries.mapM fun g => do
    let data ← (List.range g.2.size).mapM fun i => m.number (g.2.address+i) 1
    return (⟨⟨e.1,f.1,g.1⟩,g.2.codePage,data.map (·.toUInt8)⟩ : Stocked)
  return (all.flatten).flatten

/-- A file, what the system finds in it, and the same as tables. -/
structure Output where
  bytes : ByteArray
  view : View
  relocations : HashSet Nat
  /-- By the address of the slot. Library names are in lower case. -/
  imports : HashMap Nat (String × Bool × ImportName)
  /-- The start, end and record of functions. ARM64 leaves out the end, which is in the record. -/
  rows : HashSet (Nat × Nat × Nat)
  /-- Where the functions of the rows start. -/
  functions : HashSet Nat
  /-- The exception handlers that the load configuration of an i386 image allows. -/
  handlers : List Nat
  resources : List Stocked

/-- What identifies a row. -/
def rowKey (m : Machine) (u : Unwind) : Nat × Nat × Nat := (u.start,if m = .arm64 then 0 else u.stop,u.data)

def output (b : ByteArray) (v : View) (r : Runtime) : Result Output := do
  let resources ← match r.resources with
    | some t => (v.memory b).stock t
    | none => pure []
  return {
    bytes := b, view := v
    relocations := .ofList (v.relocations.toList.map (·.1))
    imports := .ofList (v.imports.toList.flatMap fun m => m.slots.toList.map fun s => (s.1,m.library.toLower,m.delayed,s.2))
    rows := .ofList (v.unwind.toList.map (rowKey v.machine))
    functions := .ofList (v.unwind.toList.map (·.start))
    handlers := (r.config.map (·.handlers.toList)).getD [], resources }

namespace Output
variable (x : Output)

def mapped : Mapped := x.view.mapped x.bytes

/-- The number that `n` bytes at an address hold when the file is loaded, if
they are all in one section. -/
def number? (a n : Nat) : Option Nat := do
  let r ← x.mapped.region a n
  if a-r.address+n ≤ r.stored then some (Elf.number x.bytes (r.offset+(a-r.address)) n)
  else if r.stored ≤ a-r.address then some 0 else none

/-- The section around an address, or one that ends there, with its number from one. -/
def around (a : Nat) : Option (Nat × Region) :=
  let found := (x.view.regions.findIdx? fun r => r.address ≤ a && a < r.address+r.size) <|>
    x.view.regions.findIdx? fun r => a == r.address+r.size
  found.bind fun i => (x.view.regions[i]?).map (i+1,·)

/-- Where the offset of address `a` in its section counts from. For thread-local data that is the start of the template, even if `/merge` has put
it into another section, since code adds the offset to the thread's copy. LLD counts from the section then, and its programs miss the variable. -/
def origin (a : Nat) : Option Nat :=
  match x.view.tls with
  | some t => if t.start ≤ a ∧ a ≤ t.stop+t.zeros then some t.start else (x.around a).map (·.2.address)
  | none => (x.around a).map (·.2.address)

/-- Memory from `a` holds `d` and then zeros, `size` bytes in all. -/
structure Shows (a size : Nat) (d : ByteArray) (r : Region) : Prop where
  region : x.mapped.region a size = some r
  fits : d.size ≤ size
  stored : d.size = 0 ∨ a-r.address+d.size ≤ r.stored
  same : d = x.bytes.extract (r.offset+(a-r.address)) (r.offset+(a-r.address)+d.size)
  zeros : Zeros x.bytes (r.offset+(a-r.address)+d.size) (r.offset+min (a-r.address+size) r.stored)

/-- What the file stores for `n` bytes at an address. -/
def stored (r : Region) (a n : Nat) : ByteArray := x.bytes.extract (r.offset+(a-r.address)) (r.offset+(a-r.address)+n)

/-- A pointer into the image, as an address relative to its base. The loader has
to correct it if the image can move. -/
def Points (a target : Nat) : Prop :=
  x.number? a x.view.machine.width = some (x.view.base+target) ∧ (x.view.fixed = true ∨ x.relocations.contains a = true)

instance (a target : Nat) : Decidable (x.Points a target) := inferInstanceAs (Decidable (_ ∧ _))

/-- Whether code can run at an address. -/
def runs (a n : Nat) : Bool := (x.mapped.region a n).any (·.execute)

/-- Bytes of code, `none` for one that a relocation of the pattern covers. -/
def code (a : Nat) (pattern : List (Option Nat)) : Bool :=
  x.runs a pattern.length && pattern.zipIdx.all fun (c,i) => c.all fun c => x.number? (a+i) 1 == some c

/-- Where a 32-bit field relative to its own end leads. -/
def follow (a : Nat) : Option Nat := do
  let v ← x.number? a 4
  let t := (a : Int)+4+Reloc.extend 32 v
  if 0 ≤ t then some t.toNat else none

/-- The address that `adrp r, …` and the instruction after it make, where that
one adds or accesses with an offset. -/
def pair (a : Nat) (second : Reloc.Field) : Option Nat := do
  let hi ← x.number? a 4
  let lo ← x.number? (a+4) 4
  let t := ((x.view.base+a : Nat) : Int)/4096*4096+Reloc.Field.read .adr hi*4096+second.read lo-x.view.base
  if 0 ≤ t then some t.toNat else none

/-- The instruction at an address, without the bits of a field. -/
def instruction (a : Nat) (mask : Nat) : Option Nat := (x.number? a 4).map (· &&& mask)

/-- Where a jump of the linker leads: a function that an incremental link moved, or on
ARM64 one that is out of reach. -/
def hop (a : Nat) : Option Nat :=
  match x.view.machine with
  | .arm64 =>
    if !x.runs a 4 then none else
    match x.instruction a 0xfc000000 with
    | some 0x14000000 => do
      let t := (a : Int)+Reloc.Field.read .branch26 (← x.number? a 4)
      if 0 ≤ t then some t.toNat else none
    | _ =>
      -- `adrp x16; add x16, x16; br x16`
      if x.runs a 12 && x.instruction a 0x9f00001f == some 0x90000010 && x.instruction (a+4) 0xffc003ff == some 0x91000210 &&
        x.number? (a+8) 4 == some 0xd61f0200 then x.pair a .add else none
  | _ => if x.runs a 5 && x.number? a 1 == some 0xe9 then x.follow (a+1) else none

/-- Whether code only jumps to address zero of the process. An `adrp` holds a distance modulo 8 GiB, and LLD cuts one that doesn't fit. -/
def quits (a : Nat) : Bool :=
  x.view.machine == .arm64 && x.runs a 12 && x.number? (a+8) 4 == some 0xd61f0200 &&
    -- `movz x16, #0; movk x16, #0, lsl #16; br x16`
    (x.number? a 4 == some 0xd2800010 && x.number? (a+4) 4 == some 0xf2a00010 ||
    -- `adrp x16; add x16, x16; br x16`
    x.instruction a 0x9f00001f == some 0x90000010 && x.instruction (a+4) 0xffc003ff == some 0x91000210 &&
      (x.number? a 4).any fun hi => (x.number? (a+4) 4).any fun lo =>
        (((x.view.base+a : Nat) : Int)/4096*4096+Reloc.Field.read .adr hi*4096+Reloc.Field.read .add lo)%2^33 == 0)

/-- Where a function that only jumps through a slot finds it. -/
def through (a : Nat) : Option Nat :=
  match x.view.machine with
  | .x64 => if x.code a [some 0xff,some 0x25,none,none,none,none] then x.follow (a+2) else none
  | .i386 => if x.code a [some 0xff,some 0x25,none,none,none,none] then do
      let v ← x.number? (a+2) 4
      if x.view.base ≤ v ∧ x.Points (a+2) (v-x.view.base) then some (v-x.view.base) else none
    else none
  | .arm64 =>
    -- `adrp x16; ldr x16, [x16]; br x16`
    if x.runs a 12 && x.instruction a 0x9f00001f == some 0x90000010 && x.instruction (a+4) 0xffc003ff == some 0xf9400210 &&
      x.number? (a+8) 4 == some 0xd61f0200 then x.pair a .access else none

end Output

/-! ## The inputs -/

/-- A link, once names are resolved. -/
structure Link where
  options : Options
  entry : Option String
  resolved : Resolved
  deriving Inhabited

def Gathered.link (g : Gathered) : Link := ⟨g.options,g.entry,g.resolved⟩

def must (x : Option α) (reason : String) : Result α := x.elim (.error reason) .ok

namespace Link
variable (l : Link)

def object? (f : Nat) : Option ObjectFile :=
  match l.resolved.files[f]? with
  | some (.object o) => some o
  | _ => none

def section? (f n : Nat) : Option Section := (l.object? f).bind (·.sections[n]?)

def dialect : Reloc.Dialect := if l.options.job.style == .gnu then .gnu else .microsoft

/-- Where an alignment is missing, linkers for Windows use 16. GNU ld and its followers
rely on 4 for the tables of i386. -/
def align (s : Section) : Nat := s.align.getD (if l.options.machine = .i386 ∧ l.options.job.style = .gnu then 4 else 16)

/-- The symbol that a relocated field at an offset names. -/
private def fieldTarget (s : Section) (offset : Nat) : Option Nat := (s.fixups.find? (·.offset == offset)).map (·.target)

/-- The section and offset of a definition. -/
private def inside (f k : Nat) : Option (Nat × Nat × Nat) := do
  let d ← l.resolved.definition f k
  let s ← (← l.object? d.1).symbols[d.2]?
  match s.location with
  | .inside n => some (d.1,n,s.value)
  | _ => none

/-- The text at a definition. -/
private def textAt (f k skip : Nat) : Option (Nat × String) := do
  let (g,n,p) ← l.inside f k
  let d := (← l.section? g n).data
  return (Elf.number d p 2,text d (p+skip) d.size)

/-- What an address slot is for. In an import library of the older kind the members are
object files. The first member has the row of the import directory (`$2`), the last
the name of the DLL (`$7`), and each other one refers to the first. -/
def slotOf (f n : Nat) : Option (String × ImportName) := do
  let some (.object o) := l.resolved.files[f]? | match l.resolved.files[f]? with
    | some (.import i) => if n = 0 then some (i.library.toLower,i.source) else none
    | _ => none
  let s ← o.sections[n]?
  if !s.name.startsWith ".idata$5" || s.size == 0 then none
  let head ← o.sections.find? fun s => s.name.startsWith ".idata$7"
  let (g,_) ← l.resolved.definition f (← fieldTarget head 0)
  let row ← (← l.object? g).sections.find? fun s => s.name.startsWith ".idata$2"
  let (_,library) ← l.textAt g (← fieldTarget row 12) 0
  match fieldTarget s 0 with
  | some k => let (hint,name) ← l.textAt f k 2; some (library.toLower,.named name hint)
  | none => some (library.toLower,.ordinal (Elf.number s.data 0 2))

/-- What a symbol stands for. -/
inductive Referent where
  | place (t : Thing) (offset : Nat)
  /-- A number that does not move with the image. A weak symbol that nothing defines is zero. -/
  | number (n : Nat)
  /-- Data of a DLL that the file does not know to be imported. The field is
  computed for the slot, and corrected when the program starts. -/
  | imported (slot : Thing)
  deriving DecidableEq, Repr, Inhabited

/-- What a definition stands for. -/
def meaning (g j : Nat) : Result Referent :=
  match l.resolved.files[g]? with
  | some (.import i) =>
    .ok (.place (if j = 0 ∨ i.kind ≠ .code then .slot g 0 else .jump g) 0)
  | some (.object o) => do
    let s ← must o.symbols[j]? s!"{o.path}: no symbol {j}"
    match s.location with
    | .absolute => return .number s.value
    | .inside n =>
      if g = 0 ∧ n = 0 then return .place (.made s.name) 0
      require (!l.resolved.discarded g o n) s!"{o.path}: {s.name} is in a discarded section"
      return .place (if (l.slotOf g n).isSome then .slot g n else .part g n) s.value
    | _ => throw s!"undefined symbol {s.name}"
  | none => .error "no such file"

/-- What symbol `k` of file `f` stands for there. -/
def referent (f k : Nat) : Result Referent :=
  if l.resolved.unmet f k then .error "undefined symbol that other files can do without" else
  match l.resolved.definition f k with
  | some (g,j) => l.meaning g j
  | none => do
    let s ← must ((l.object? f).bind (·.symbols[k]?)) "no such symbol"
    match l.resolved.named ("__imp_" ++ s.name) with
    | some (g,j) => match ← l.meaning g j with
      | .place t 0 => return .imported t
      | _ => throw s!"{s.name} is not an import"
    | none =>
      require ((l.resolved.table.find? s.name).any (·.chosen.isSome)) s!"undefined symbol {s.name}"
      return .number 0

/-- Whether symbol `k` of file `f` stands for a whole section. References by it have an
addend, and may be to the middle of a function. -/
def whole (f k : Nat) : Bool := (do
  let o ← l.object? f
  let s ← o.symbols[k]?
  match s.location with
  | .inside n => return s.storage == 3 && s.value == 0 && s.name == (← o.sections[n]?).name
  | _ => none : Option Bool).getD false

/-- The address that symbol `k` of file `f` has if it stands for this place. -/
def reach (im : Image) (f k : Nat) (t : Thing) (offset : Nat) : Option Nat :=
  if l.whole f k then (im.at t).map (·+offset) else im.reach t offset

/-- What a name that the command line uses stands for. -/
def named (name : String) : Result Referent :=
  match l.resolved.named name with
  | some (g,j) => l.meaning g j
  | none => .error s!"undefined symbol {name}"

/-- The rule of a relocation, if it does anything. -/
def rule? (q : Fixup) : Result (Option Reloc.Rule) :=
  match Reloc.entry l.dialect l.options.machine q.kind with
  | .none => .ok none
  | .refused reason => .error s!"relocation type {q.kind}: {reason}"
  | .rule r => .ok (some r)

/-- A pointer to imported data that Clang and GCC add for a name that may be in
a DLL. The import slot does as well, since it will hold the same. -/
def pointer? (f n : Nat) : Option Thing := do
  let s ← l.section? f n
  let w := l.options.machine.width
  let [q] := s.fixups.toList | none
  if s.flags &&& 0xa0000000 != 0 || s.size != w || q.offset != 0 || q.addend != 0 || Elf.number s.data 0 w != 0 then none
  let some r := (l.rule? q).toOption.join | none
  if r.formula ≠ .address ∨ r.field.width ≠ w then none
  match l.referent f q.target with
  | .ok (.imported t) => some t
  | _ => none

/-- The name of the directory for thread-local storage. -/
def threads : String := l.options.machine.decorate "_tls_used"

/-- The name of the load configuration. -/
def config : String := l.options.machine.decorate "_load_config_used"

/-- No loaded file has the directory for thread-local storage. Linkers write none then, and thread-local variables can't be used. A library
that has it doesn't count if nothing asks for that member. -/
def threadless : Bool := (l.resolved.named l.threads).isNone

/-- Linkers leave out the load configuration if its name is only a weak or alternate one for something else. GNU ld never writes it. -/
def unconfigured : Bool :=
  l.options.bfd || ((l.resolved.table.find? l.config).bind (·.chosen)).any (·.claim matches .fallback ..)

/-- The names whose directories have to be there if they are defined. -/
def directories : List String := l.threads :: if l.unconfigured then [] else [l.config]

/-- A field with the address or the length of the list of exception handlers. -/
def lists (f : Nat) (q : Fixup) : Bool :=
  l.options.machine == .i386 && match l.referent f q.target with
    | .ok (.place (.made name) _) => ["___safe_se_handler_table","___safe_se_handler_count"].contains name
    | _ => false

/-- Bytes of a part that linkers complete: the alignment of the thread-local
template, in the directory that the C runtime defines, and where the load configuration has the
exception handlers. `Threaded` and `Handled` say what they do. -/
def completed (f n : Nat) (s : Section) : List (Nat × Nat) :=
  (match l.named l.threads with
    | .ok (.place (.part g m) p) => if g = f ∧ m = n then [(p+4*l.options.machine.width+4,4)] else []
    | _ => []) ++
  if l.options.machine = .i386 then (s.fixups.toList.filter (l.lists f)).map fun q => (q.offset,4) else []

/-- Whether symbol `k` of file `f` is a weak name that nothing defines. -/
def absent (f k : Nat) : Bool := l.resolved.absent f k

/-- S, and the numbers of its section. An address that the image has no
place for is an error. -/
def target (x : Output) (im : Image) (f : Nat) (q : Fixup) : Result (Reloc.Target × Option Nat) := do
  let place := fun (t : Thing) (offset : Nat) => do
    let a ← must (l.reach im f q.target t offset) s!"{repr t} has no address"
    let inside := if im.at t = some (a-offset) then a-offset else a
    return (({ rva := a, origin := (x.origin inside).map (Int.ofNat ·), number := (x.around inside).map (·.1) } : Reloc.Target),a)
  match ← l.referent f q.target with
  | .number n => return ({ rva := (n : Int)-x.view.base, absolute := true },none)
  | .place t offset => return ((← place t offset).1,none)
  | .imported t => let (t,a) ← place t 0; return (t,some a)

end Link

/-! ## Contents -/

/-- A relocated field of a part that is at address `a`, and what it may hold. -/
structure Field where
  offset : Nat
  rule : Reloc.Rule
  target : Reloc.Target
  addend : Int
  /-- What the input holds there. -/
  old : Nat
  /-- The slot whose value has to be added when the program starts. -/
  correction : Option Nat
  /-- The symbol is a weak name that nothing defines. -/
  absent : Bool
  deriving Repr, Inhabited

def Field.span (f : Field) : Nat × Nat := (f.offset,f.rule.field.width)

/-- The fields of a part. -/
def Link.fields (l : Link) (x : Output) (im : Image) (f : Nat) (s : Section) : Result (List Field) :=
  s.fixups.toList.filterMapM fun q => do
    match ← l.rule? q with
    | none => return none
    | some rule =>
      if l.lists f q then return none
      let (target,correction) ← label s!"field at {q.offset}" (l.target x im f q)
      return some ⟨q.offset,rule,target,q.addend,← CoreLink.field s.data q.offset rule.field.width,correction,l.absent f q.target⟩

/-- How far behind its field a direct call or jump counts from. `none` for any other field, such as a pointer. -/
def Field.calls? (x : Output) (a : Nat) (f : Field) : Option Nat :=
  if f.rule = ⟨.relative 0,.branch26⟩ then some 0 else
  if (f.rule = ⟨.relative 4,.bytes 4 .signed⟩ ∨ f.rule = ⟨.relative 4,.bytes 4 .wrap⟩) ∧ x.runs (a+f.offset-1) 5 = true ∧
    ((x.number? (a+f.offset-1) 1).any [0xe8,0xe9].contains) = true then some 4 else none

/-- The value `w` of a field is what the relocation asks for. A branch may also
go to a jump that leads there. If the relocation asks for the jump to a function that was
moved, as pointers do, a call may go to the function itself. A program never makes a direct call to a
weak name that nothing defines, since address zero is out of its reach. All linkers cut the distance to 32 bits, or on ARM64 send it to a
jump that would lead there. -/
def Field.Holds (x : Output) (a : Nat) (f : Field) (w : Nat) : Prop :=
  (f.rule.apply ⟨x.view.base,a+f.offset⟩ f.target f.addend f.old).toOption = some w ∨
    (f.rule = ⟨.relative 0,.branch26⟩ ∧ f.rule.field.rest w = f.rule.field.rest f.old ∧
      0 ≤ ((a+f.offset : Nat) : Int)+f.rule.field.read w ∧
      (x.hop (((a+f.offset : Nat) : Int)+f.rule.field.read w).toNat).map Int.ofNat =
        some (f.target.rva+(f.rule.field.read f.old+f.addend))) ∨
    (f.rule.field.read f.old+f.addend = 0 ∧ f.rule.field.rest w = f.rule.field.rest f.old ∧ 0 ≤ f.target.rva ∧
      ((f.calls? x a).any fun n =>
        (x.hop f.target.rva.toNat).map Int.ofNat == some (((a+f.offset : Nat) : Int)+n+f.rule.field.read w)) = true) ∨
    (f.absent = true ∧ f.target.absolute = true ∧ f.target.rva = -(x.view.base : Int) ∧ f.calls? x a = some 4 ∧
      ((⟨.relative 4,.bytes 4 .wrap⟩ : Reloc.Rule).apply ⟨x.view.base,a+f.offset⟩ f.target f.addend f.old).toOption = some w) ∨
    (f.absent = true ∧ f.target.absolute = true ∧ f.target.rva = -(x.view.base : Int) ∧ f.rule = ⟨.relative 0,.branch26⟩ ∧
      f.rule.field.read f.old+f.addend = 0 ∧ f.rule.field.rest w = f.rule.field.rest f.old ∧
      0 ≤ ((a+f.offset : Nat) : Int)+f.rule.field.read w ∧ x.quits (((a+f.offset : Nat) : Int)+f.rule.field.read w).toNat = true)

instance (x : Output) (a : Nat) (f : Field) (w : Nat) : Decidable (f.Holds x a w) := inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _ ∨ _))

/-- The loader corrects a field exactly if its value moves with the image. -/
def Field.Moves (x : Output) (a : Nat) (f : Field) : Prop :=
  x.view.fixed = true ∨ match f.rule.rebase f.target with
    | .ok none => x.relocations.contains (a+f.offset) = false
    | .ok (some k) => k = x.view.machine.rebase ∧ x.relocations.contains (a+f.offset) = true
    | .error _ => False

instance (x : Output) (a : Nat) (f : Field) : Decidable (f.Moves x a) := by
  unfold Field.Moves
  have : Decidable (match f.rule.rebase f.target with
    | .ok none => x.relocations.contains (a+f.offset) = false
    | .ok (some k) => k = x.view.machine.rebase ∧ x.relocations.contains (a+f.offset) = true
    | .error _ => False) := by split <;> infer_instance
  infer_instance

/-- `d` is the contents of a part at address `a`: each field holds what it should and every
other byte is that of the input. -/
structure Relocated (l : Link) (x : Output) (im : Image) (f n : Nat) (s : Section) (a : Nat) (d : ByteArray) : Prop where
  size : d.size = s.data.size
  fields : ∃ fs, l.fields x im f s = .ok fs ∧
    (wipe d (fs.map (·.span) ++ l.completed f n s)).data = (wipe s.data (fs.map (·.span) ++ l.completed f n s)).data ∧
    (fs.map (·.span)).Pairwise Apart ∧
    ∀ q ∈ fs, q.offset+q.rule.field.width ≤ d.size ∧ q.Holds x a (Elf.number d q.offset q.rule.field.width) ∧ q.Moves x a ∧
      (q.correction.all fun slot => im.corrections.contains (slot,a+q.offset,8*q.rule.field.width)) = true

/-- What a part needs of its memory. MinGW objects mark lists of functions as writable, but
LLD makes them read-only, since nothing writes them. -/
def Link.flags (l : Link) (s : Section) : Nat :=
  if [".CRT",".ctors",".dtors"].contains (ownName l.options.job s.name) then s.flags &&& 0x7fffffff else s.flags

/-- What a part is at its address. -/
structure Held (l : Link) (x : Output) (im : Image) (f n : Nat) (s : Section) (a : Nat) : Prop where
  aligned : l.align s ∣ a
  full : s.size ≠ 0 → ∃ r d, x.Shows a s.size d r ∧ allows (l.flags s) r = true ∧ Relocated l x im f n s a d
  /-- An empty part has no fields. -/
  empty : s.size = 0 → s.fixups.size = 0

/-! ## Delayed imports

A slot of a DLL that is loaded late first points to code of the linker, which
calls `__delayLoadHelper2` with the DLL's row in the directory and the slot, then
jumps to what that found. -/

/-- The code that all functions of a DLL share, and where its operands are: the row and the helper. -/
def resolver : Machine → List (Option Nat) × Nat × Nat
  | .x64 => (some <$> [0x48,0x89,0x4c,0x24,0x08,0x48,0x89,0x54,0x24,0x10,0x4c,0x89,0x44,0x24,0x18,0x4c,0x89,0x4c,0x24,0x20,
      0x48,0x83,0xec,0x68,0x66,0x0f,0x7f,0x44,0x24,0x20,0x66,0x0f,0x7f,0x4c,0x24,0x30,0x66,0x0f,0x7f,0x54,0x24,0x40,0x66,
      0x0f,0x7f,0x5c,0x24,0x50,0x48,0x8b,0xd0,0x48,0x8d,0x0d]) ++ [none,none,none,none,some 0xe8,none,none,none,none] ++
      (some <$> [0x66,0x0f,0x6f,0x44,0x24,0x20,0x66,0x0f,0x6f,0x4c,0x24,0x30,0x66,0x0f,0x6f,0x54,0x24,0x40,0x66,0x0f,0x6f,
        0x5c,0x24,0x50,0x48,0x8b,0x4c,0x24,0x70,0x48,0x8b,0x54,0x24,0x78,0x4c,0x8b,0x84,0x24,0x80,0,0,0,0x4c,0x8b,0x8c,0x24,
        0x88,0,0,0,0x48,0x83,0xc4,0x68,0xff,0xe0]) |> (·,54,59)
  | .i386 => ([some 0x51,some 0x52,some 0x50,some 0x68,none,none,none,none,some 0xe8,none,none,none,none,some 0x5a,some 0x59,
      some 0xff,some 0xe0],4,9)
  | .arm64 => ((some <$> [0xfd,0x7b,0xb2,0xa9,0xfd,0x03,0x00,0x91,0xe0,0x07,0x01,0xa9,0xe2,0x0f,0x02,0xa9,0xe4,0x17,0x03,0xa9,
      0xe6,0x1f,0x04,0xa9,0xe8,0x2b,0x00,0xf9,0xe0,0x07,0x03,0xad,0xe2,0x0f,0x04,0xad,0xe4,0x17,0x05,0xad,0xe6,0x1f,0x06,0xad,
      0xe1,0x03,0x11,0xaa]) ++ List.replicate 16 none ++
      (some <$> [0x40,0x00,0x3f,0xd6,0xf0,0x03,0x00,0xaa,0xe6,0x1f,0x46,0xad,0xe4,0x17,0x45,0xad,0xe2,0x0f,0x44,0xad,0xe0,0x07,
      0x43,0xad,0xe8,0x2b,0x40,0xf9,0xe6,0x1f,0x44,0xa9,0xe4,0x17,0x43,0xa9,0xe2,0x0f,0x42,0xa9,0xe0,0x07,0x41,0xa9,0xfd,0x7b,
      0xce,0xa8,0x00,0x02,0x1f,0xd6]),48,56)

/-- What an operand that is an address says, in the resolver or in the short code before it. -/
def Output.operand (x : Output) (a : Nat) : Option Nat :=
  match x.view.machine with
  | .x64 => x.follow a
  | .i386 => (x.number? a 4).bind fun v => if x.view.base ≤ v ∧ x.Points a (v-x.view.base) then some (v-x.view.base) else none
  | .arm64 => x.pair a .add

/-- The first contents of a delayed slot: code that puts the slot's address in a
register and goes to a resolver. Returns the row of the DLL and the helper that this one uses. -/
def Output.late (x : Output) (slot : Nat) : Option (Nat × Nat) := do
  let v ← x.number? slot x.view.machine.width
  let a := v-x.view.base
  if ¬(x.view.base ≤ v ∧ x.Points slot a) then none
  let resolve ← match x.view.machine with
    | .x64 => if x.code a [some 0x48,some 0x8d,some 0x05,none,none,none,none,some 0xe9,none,none,none,none] &&
        x.operand (a+3) == some slot then x.follow (a+8) else none
    | .i386 => if x.code a [some 0xb8,none,none,none,none,some 0xe9,none,none,none,none] &&
        x.operand (a+1) == some slot then x.follow (a+6) else none
    | .arm64 =>
      if x.runs a 12 && x.instruction a 0x9f00001f == some 0x90000011 && x.instruction (a+4) 0xffc003ff == some 0x91000231 &&
        x.operand a == some slot then x.hop (a+8) else none
  let (pattern,row,helper) := resolver x.view.machine
  if !x.code resolve pattern then none
  if x.view.machine = .arm64 ∧ ¬(x.instruction (resolve+48) 0x9f00001f = some 0x90000000 ∧
    x.instruction (resolve+52) 0xffc003ff = some 0x91000000 ∧ x.instruction (resolve+56) 0x9f00001f = some 0x90000002 ∧
    x.instruction (resolve+60) 0xffc003ff = some 0x91000042) then none
  return (← x.operand (resolve+row),← if x.view.machine = .i386 then x.follow (resolve+helper) else x.operand (resolve+helper))

/-- The rows of the directory for delayed DLLs, with the DLL that each is for. -/
def Output.delays (x : Output) : List (Nat × Import) :=
  (x.view.imports.toList.filter (·.delayed)).zipIdx.map fun (m,i) => ((x.view.directory 13).1+32*i,m)

/-! ## Placed things -/

/-- The list of corrections from `a` up to `b`. It starts with the number of its format. -/
def Output.corrections (x : Output) (a b : Nat) : Option (List (Nat × Nat × Nat)) :=
  if a = b then some [] else do
    if a+12 > b ∨ (b-a)%12 ≠ 0 ∨ x.number? a 4 ≠ some 0 ∨ x.number? (a+4) 4 ≠ some 0 ∨ x.number? (a+8) 4 ≠ some 1 then none
    (List.range ((b-a)/12-1)).mapM fun i => do
      let p := a+12*(i+1)
      return (← x.number? p 4,← x.number? (p+4) 4,← x.number? (p+8) 4)

def listStart : String := "__RUNTIME_PSEUDO_RELOC_LIST__"
def listEnd : String := "__RUNTIME_PSEUDO_RELOC_LIST_END__"

/-- What the linker's own symbols stand for. A program needs both ends of the list of corrections to go through it, so if it has only one
of them there must be nothing to correct. -/
def Link.Made (l : Link) (x : Output) (im : Image) (name : String) (a : Nat) : Prop :=
  let is := fun s => name = l.options.machine.decorate s
  if is "__ImageBase" ∨ name = "__image_base__" then a = 0
  else if is listStart then
    ((im.at (.made (l.options.machine.decorate listEnd))).elim im.corrections.isEmpty fun b => x.corrections a b == some im.corrections) = true
  else if is listEnd then ((im.at (.made (l.options.machine.decorate listStart))).isSome || im.corrections.isEmpty) = true
  else False

instance (l : Link) (x : Output) (im : Image) (name : String) (a : Nat) : Decidable (l.Made x im name a) := by
  unfold Link.Made
  infer_instance

/-- Whether two imports get the same address. The hint is where the loader looks for a name first. A DLL that is loaded `late` is asked by name alone,
and linkers leave the hint out. -/
def sameSource (late : Bool) : ImportName → ImportName → Bool
  | .named a h, .named b k => a == b && (h == 0 || h == k || (late && k == 0))
  | a, b => a == b

/-- What memory has at the address of each thing. -/
def Link.Placed (l : Link) (x : Output) (im : Image) (t : Thing) (a : Nat) : Prop :=
  match t with
  | .part f n =>
    ((l.pointer? f n).any fun slot => im.at slot == some a) = true ∨
      ∃ s, l.section? f n = some s ∧ Held l x im f n s a
  | .slot f n => ∃ library source, l.slotOf f n = some (library,source) ∧
    ((x.imports[a]?).any fun i => i.1 == library && i.2.1 == l.options.delayed.contains library && sameSource (l.options.delayed.contains library) source i.2.2) = true ∧
      (l.options.delayed.contains library = true → ∃ row helper, x.late a = some (row,helper) ∧
        (x.delays.any fun d => d.1 == row && d.2.slots.any (·.1 == a)) = true ∧
        ∃ t offset, l.named l.options.helper = .ok (.place t offset) ∧ im.reach t offset = some helper)
  | .jump f => ∃ slot, im.at (.slot f 0) = some slot ∧ x.through a = some slot
  | .made name => l.Made x im name a

/-- At `j` is a jump to the place in code that a key of `Image.routes` stands for. -/
def Link.Routed (l : Link) (x : Output) (im : Image) (k : Nat × Nat × Nat) (j : Nat) : Prop :=
  ((l.section? k.1 k.2.1).any fun s => s.flags &&& 0x20000000 != 0) = true ∧ (im.at (.part k.1 k.2.1)).isSome = true ∧
    x.hop j = (im.at (.part k.1 k.2.1)).map (·+k.2.2)

instance (l : Link) (x : Output) (im : Image) (k : Nat × Nat × Nat) (j : Nat) : Decidable (l.Routed x im k j) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-! ## Storage -/

/-- Who uses some memory. -/
inductive Use where
  /-- A part that nothing else may overlap. -/
  | alone
  /-- Read-only contents, of which a link that folds equal ones needs a single copy. -/
  | shared
  /-- The system, which may use a place in several ways. -/
  | system
  deriving DecidableEq, Repr, Inhabited

structure Span where
  start : Nat
  size : Nat
  use : Use
  deriving DecidableEq, Repr, Inhabited

def Compatible (s t : Span) : Prop :=
  s.start+s.size ≤ t.start ∨ t.start+t.size ≤ s.start ∨ (s.use = t.use ∧ s.use ≠ .alone)

/-- The memory of a thing. -/
def Link.span? (l : Link) (im : Image) : Thing × Nat → Option Span
  | (.part f n,a) =>
    if (l.pointer? f n).any fun slot => im.at slot == some a then none else
      (l.section? f n).bind fun s => if s.size = 0 then none else
        some ⟨a,s.size,if s.flags &&& 0x80000000 != 0 || !l.options.folds then .alone else .shared⟩
  | _ => none

/-- The jumps that an incremental link left behind. -/
def Image.jumps (im : Image) (m : Machine) : List Span :=
  im.routes.toList.map fun p => ⟨p.2,if m = .arm64 then 4 else 5,.alone⟩

/-- Addresses that relocations of the parts may ask the loader to correct. `Field.Moves` says
which of them have to be in the list. -/
def Link.moving (l : Link) (x : Output) (im : Image) : HashSet Nat :=
  .ofList <| im.place.toList.flatMap fun (t,a) =>
    match t with
    | .part f n => match l.section? f n with
      | some s => s.fixups.toList.map fun q => a+q.offset
      | none => []
    | .slot .. => [a]
    | .jump _ => if x.view.machine = .i386 then [a+2] else []
    | .made _ => []

/-- Fields that the startup code has to correct. -/
def Link.corrected (l : Link) (im : Image) : HashSet Nat :=
  .ofList <| im.place.toList.flatMap fun (t,a) =>
    match t with
    | .part f n => match l.section? f n with
      | some s => s.fixups.toList.filterMap fun q => match l.referent f q.target with
        | .ok (.imported _) => some (a+q.offset)
        | _ => none
      | none => []
    | _ => []

/-! ## Exception rows -/

/-- Fields by their position. -/
def byOffset (s : Section) : HashMap Nat Fixup := s.fixups.foldl (fun m q => m.insert q.offset q) {}

/-- A section of a group that no symbol names, so that nothing tells which group it is.
`strip` makes such rows from GCC's `.pdata$NAME`, as in Debian's `libstdc++.a`. -/
def Section.nameless (s : Section) : Bool := s.flags &&& 0x1000 != 0 && s.comdat.isNone

/-- The rows that the inputs have for functions of the image. LLD leaves out nameless ones. With
`strict` they are listed all the same. -/
def Link.rows (l : Link) (x : Output) (im : Image) (strict : Bool := false) : Result (List (Nat × Nat × Nat)) := do
  let m := l.options.machine
  if m = .i386 then return []
  let size := if m = .arm64 then 8 else 12
  let all ← (List.range l.resolved.files.size).mapM fun f => do
    let some o := l.object? f | return []
    let parts ← (List.range o.sections.size).mapM fun n => do
      let some s := o.sections[n]? | return []
      if !isRows l.options.job s.name || l.resolved.discarded f o n then return []
      let fields := byOffset s
      -- S + A, and none if S has no address.
      let read := fun (p : Nat) => label s!"{o.path}: {s.name}+{p}" do
        let w ← CoreLink.field s.data p 4
        let some q := fields[p]? | return some (w,false)
        match ← l.referent f q.target with
        | .place (.part g k) offset => match im.at (.part g k) with
          | some a =>
            let v := ((a+offset : Nat) : Int)+Reloc.extend 32 w+q.addend
            require (0 ≤ v) "negative address"
            return some (v.toNat,true)
          | none => return none
        | _ => throw "not a function"
      let some r := (l.rule? ⟨0,if m = .arm64 then 2 else 3,0,0⟩).toOption.join | throw "no rule for exception rows"
      require (s.fixups.all fun q => ((l.rule? q).toOption.join).all (· == r)) s!"{o.path}: unsupported relocation in exception rows"
      let rows ← (List.range (s.data.size/size)).mapM fun i => do
        -- The function can be in a section that lost to another file, or that nothing uses.
        let some (.ok (.place (.part g k) _)) := (fields[size*i]?).map fun q => l.referent f q.target | return none
        if (im.at (.part g k)).isNone then return none
        let some (start,_) ← read (size*i) | return none
        if Section.nameless s && !x.functions.contains start then return if strict then some (start,0,0) else none
        if m = .arm64 then
          let some (data,_) ← read (size*i+4) | throw s!"{o.path}: the unwind record of the function at {start} has no address"
          return some (start,0,data)
        let some (stop,_) ← read (size*i+4) | return none
        let some (data,_) ← read (size*i+8) | throw s!"{o.path}: the unwind record of the function at {start} has no address"
        return some (start,stop,data)
      return rows.filterMap id
    return parts.flatten
  return all.flatten

/-! ## Tables made of many sections

The C runtime finds its lists of functions by the order of sections: linkers sort
by the text after `$` what belongs to one output section. -/

/-- Whether the order and the neighbors of such sections mean something. For
code, constants and variables they do not. -/
def listed (j : Job) (name : String) : Bool :=
  let own := ownName j name
  !own.startsWith ".debug" && ![".text",".data",".rdata",".bss",".xdata",".pdata",".idata",".rsrc",".eh_frame",".gcc_except_table",
    ".edata",".didat",".drectve",".reloc",Link.headers].contains own

/-- The table that a section belongs to. The names of `.CRT$XCA` and `.CRT$XCZ` are around those of one
of the lists in `.CRT`, which may be in any order. -/
def tableName (j : Job) (name : String) : String :=
  if name.startsWith ".CRT$" then (name.take 7).toString else ownName j name

/-- What GNU ld keeps under `--gc-sections` though nothing refers to it: the `KEEP` patterns of its scripts for i386pep and i386pe, as
`ld --verbose` of 2.41.90 prints them. -/
def scriptKeeps (name : String) : Bool :=
  [".init",".fini",".ctors",".ctor",".dtors",".dtor",".gcc_except_table",".jcr",".rdata_runtime_pseudo_reloc",".tls",".rsrc",".idata$2",
      ".idata$3",".idata$4",".idata$5",".idata$6",".idata$7"].contains name ||
    [".ctors.",".dtors.",".eh_frame",".pdata",".xdata",".CRT$XC",".CRT$XI",".CRT$XL",".CRT$XP",".CRT$XT",".tls$",".rsrc$"].any
      fun (p : String) => name.startsWith p

/-- A section of such a table. -/
structure Member where
  file : Nat
  number : Nat
  section_ : Section
  /-- It has to be there if any of the table is. -/
  needed : Bool
  deriving Inhabited

/-- Whether a section outside of groups stays in its table without a reference. Called `ld` with `--gc-sections`, a linker drops a member of a
table that the program made itself, such as `.fuzz`, as GNU ld does. -/
def Link.fixed (l : Link) (s : Section) : Bool :=
  !l.options.job.collect || s.flags &&& 0x1000 == 0 && (!l.options.bfd || scriptKeeps s.name)

/-- The attributes that keep a section of the table `name` apart from the others. GNU ld goes by the name alone, and so do all linkers for `.CRT`.
LLD makes an output section for each name and set of attributes, but thread-local data and constructors have to be in one place. -/
def Link.kind (l : Link) (name : String) (s : Section) : Nat :=
  if l.options.bfd || [".tls",".ctors",".dtors"].contains name || name.startsWith ".CRT" then 0 else s.flags &&& 0xfe0000e0

/-- The tables of a link by name, given what stays. LLD has discardable and executable sections elsewhere. In a
table of GNU ld they have their place, but don't have to be there. A section of a group that lost, or whose parent is
not in the image, is not part of one. -/
def Link.tablesOf (l : Link) (kept : Thing → Bool) : HashMap String (List Member) := Id.run do
  let mut out : HashMap String (List Member) := {}
  for f in (List.range l.resolved.files.size).reverse do
    let some o := l.object? f | continue
    if !o.sections.any fun s => listed l.options.job s.name then continue
    let leaders := o.leaders
    for n in (List.range o.sections.size).reverse do
      let some s := o.sections[n]? | continue
      if s.dropped || !l.options.bfd && (s.discardable || s.flags &&& 0x20000000 != 0) || !listed l.options.job s.name || l.resolved.discarded f o n then continue
      let needed := s.size != 0 && !(s.discardable || s.flags &&& 0x20000000 != 0) && match s.parent leaders with
        | some p => kept (.part f p)
        | none => l.fixed s
      if !needed && !kept (.part f n) then continue
      let name := tableName l.options.job s.name
      out := out.insert name (⟨f,n,s,needed⟩ :: out.getD name [])
  return out

def Link.tables (l : Link) (im : Image) : HashMap String (List Member) := l.tablesOf fun t => (im.at t).isSome

/-- `p` is one of `ms`, whether it is needed or not. -/
def Member.Among (p : Member) (ms : List Member) : Prop := ∃ m ∈ ms, m.file = p.file ∧ m.number = p.number ∧ m.section_ = p.section_

/-- `p` may come before `q`, which has the same name, by the order of the inputs. Groups are in no order within a file. -/
def Member.before (p q : Member) : Bool :=
  decide (p.file < q.file) || p.file == q.file && (decide (p.number < q.number) || p.section_.comdat.isSome || q.section_.comdat.isSome)

/-- Whether the sections `a` come before the sections `b`. GNU ld's script has `.tls$AAA` ahead of `.tls`, and all others by name. -/
def Link.earlier (l : Link) (a b : String) : Bool :=
  if l.options.bfd && a == ".tls$AAA" then !decide (b < ".tls") else if l.options.bfd && b == ".tls$AAA" then decide (a < ".tls") else decide (a < b)

/-- The place of a section among those of its name, if there is an order file. Those that it doesn't list come last. -/
def Link.rank (l : Link) (m : Member) : Nat :=
  let ranks := l.options.ranks
  if ranks.isEmpty then 0 else (((l.object? m.file).bind (headOf · m.section_)).bind (ranks[·]?)).getD (ranks.size+1)

/-- `p` may come before `q`, by the names, then the order file and then the inputs. -/
def Link.sorted (l : Link) (p q : Member) : Bool :=
  if p.section_.name != q.section_.name then l.earlier p.section_.name q.section_.name else
  decide (l.rank p < l.rank q) || l.rank p == l.rank q && p.before q

/-- Lists of functions that a program calls may have null pointers in between. Any table may
have zeros in between if the command asks for an incremental link. -/
def Link.spaced (l : Link) (name : String) : Bool := name.startsWith ".CRT" || l.options.incremental

/-- Whether the members of libraries may be in any order in a table. An incremental link that loads
them in another order than before may leave them where they are, except in lists of the C runtime. -/
def Link.loose (l : Link) (name : String) : Bool :=
  l.options.incremental && ![".CRT",".ctors",".dtors",".tls",".init_array",".fini_array"].any fun (p : String) => name.startsWith p

/-- `p` may come before `q` in the table `name`. -/
def Link.before (l : Link) (name : String) (p q : Member) : Bool :=
  let library := fun (m : Member) => (l.object? m.file).any (·.path.endsWith ")")
  l.sorted p q || l.loose name && p.section_.name == q.section_.name && library p && library q

/-- The members follow each other from `a` on. -/
def Link.Follows (l : Link) (x : Output) (space : Bool) (a : Nat) : List (Member × Nat) → Prop
  | [] => True
  | (m,b) :: rest => (b = up (l.align m.section_) a ∨ space = true ∧ a ≤ b ∧ ∃ r d, x.Shows a (b-a) d r ∧ d.size = 0) ∧
      l.Follows x space (b+m.section_.size) rest

/-- Nothing else is between these members of the table `name`. -/
def Link.Chain (l : Link) (x : Output) (name : String) : List (Member × Nat) → Prop
  | [] => True
  | (m,a) :: rest => l.Follows x (l.spaced name) (a+m.section_.size) rest

/-- A table is complete if some of it is in the image: the members are at the given
addresses, and those of one kind are in order and next to each other. -/
structure Link.Listed (l : Link) (x : Output) (im : Image) (name : String) (ms : List Member) (places : List (Member × Nat)) : Prop where
  known : ∀ p ∈ places, p.1.Among ms ∧ im.at (.part p.1.file p.1.number) = some p.2
  all : ∀ m ∈ ms, ∃ p ∈ places, p.1.file = m.file ∧ p.1.number = m.number ∧ im.at (.part m.file m.number) = some p.2
  ordered : (places.map (·.1)).Pairwise fun p q => l.kind name p.section_ = l.kind name q.section_ → l.before name p q = true
  follows : ∀ kind, l.Chain x name (places.filter fun p => l.kind name p.1.section_ == kind)

/-! ## Exports -/

namespace Link
variable (l : Link)

/-- Whether a DLL exports the definitions of its own objects. MinGW does so unless something else is exported. -/
def exportsAll : Bool := l.options.exportAll || l.options.job.style == .gnu && l.options.library && l.options.exports.isEmpty

/-- A name as a DLL exports it. -/
def bare (name : String) : String := if l.options.machine = .i386 && name.startsWith "_" then (name.drop 1).toString else name

/-- Whether the rule of the linker lets such a DLL export a global symbol, whatever it stands for. -/
def isShared (name : String) (f k : Nat) : Bool :=
  (l.object? f).any fun o => (o.symbols[k]?).any fun s =>
    let m := l.options.machine
    let reserved := Reserved.of m l.options.bfd
    f != 0 && s.isGlobal &&
      !name.startsWith "__imp_" && !((l.resolved.table.find? ("__imp_" ++ name)).any (·.chosen.isSome)) &&
      !reserved.has (if l.options.bfd then l.bare name else name) && !l.options.excluded.any (fun n => name == m.decorate n) &&
      !reserved.hides l.options.job.privates l.options.job.wholes o.path

/-- A global definition that such a DLL has to export. What a library for importing defines is none of it. -/
def isAutomatic (name : String) (f k : Nat) : Bool :=
  l.isShared name f k && (l.object? f).any fun o => (o.symbols[k]?).any fun s =>
    match s.location with | .inside n => !l.resolved.discarded f o n | .common => true | _ => false

/-- The definitions that nobody has to name. -/
def definitions : List Ask :=
  if !l.exportsAll then [] else l.resolved.table.globals.toList.filterMap fun g => do
    let (f,k) ← l.resolved.named g.name
    -- LLD leaves out weak definitions.
    if g.chosen.any (·.claim matches .fallback ..) then none
    if l.isAutomatic g.name f k then some { name := l.bare g.name, target := .inr g.name } else none

/-- An `Ask` with a name that `--kill-at` has cut. -/
def _root_.PeLink.Meaning.Ask.cut (last : Bool) (a : Ask) : Ask := {a with name := PeLink.Link.cut last a.name}

/-- The names that these get. -/
def automatic : List Ask := if l.options.cuts then cutNamed Ask.wish (Ask.cut false) l.definitions else l.definitions

/-- What the DLL has to export, before GNU ld cuts names. -/
def wanting : List Ask :=
  let own := l.automatic
  -- An export with a name that was asked for comes before one that nobody named. LLD forgets what only an object says of it.
  let replaced := if l.options.bfd then ∅ else HashSet.ofList (own.map (·.name))
  let chosen := l.options.exports.filter fun a => !(a.directive && replaced.contains a.name)
  let named := HashSet.ofList (chosen.map (·.name))
  chosen ++ own.filter fun a => !named.contains a.name

/-- What the DLL has to export. -/
def asked : List Ask := if l.options.bfd && l.options.job.killAt then cutNamed Ask.wish (Ask.cut true) l.wanting else l.wanting

/-- An export leads to what was asked for. -/
def Serves (im : Image) (e : Export) (a : Ask) : Prop :=
  (a.nameless = true ∨ a.name ∈ e.names) ∧ (a.ordinal.all (· == e.ordinal)) = true ∧
    match a.target with
    | .inl t => e.target = t
    | .inr name => match l.named name with
      | .ok (.place t offset) => ((im.reach t offset).any fun b => decide (e.target = .address b)) = true
      | _ => False

instance (im : Image) (e : Export) (a : Ask) : Decidable (l.Serves im e a) := by
  unfold Serves
  have : Decidable (match a.target with
    | .inl t => e.target = t
    | .inr name => match l.named name with
      | .ok (.place t offset) => ((im.reach t offset).any fun b => decide (e.target = .address b)) = true
      | _ => False) := by
    split
    · infer_instance
    · split <;> infer_instance
  infer_instance

/-- Every export was asked for, under each of its names. -/
def Asked (im : Image) (e : Export) : Prop :=
  (e.names = [] → ∃ a ∈ l.asked, a.nameless = true ∧ l.Serves im e a) ∧ ∀ n ∈ e.names, ∃ a ∈ l.asked, a.name = n ∧ l.Serves im e a

instance (im : Image) (e : Export) : Decidable (l.Asked im e) := by unfold Asked; infer_instance

/-! ## The whole file -/

/-- The address of a directory is that of a symbol, if there is one. -/
def Directed (x : Output) (im : Image) (i : Nat) (name : String) : Prop :=
  match l.named name with
  | .ok (.place t offset) => im.reach t offset = some (x.view.directory i).1
  | _ => (x.view.directory i).1 = 0

instance (x : Output) (im : Image) (i : Nat) (name : String) : Decidable (l.Directed x im i name) := by
  unfold Directed; split <;> infer_instance

/-- IMAGE_DLLCHARACTERISTICS_* that do something. High entropy says where to move an image that can move, only
programs are aware of terminal servers, and 0x400 is about the handlers of i386. GNU ld does not set the latter. -/
def protections (p : Nat) : Nat :=
  -- `Handled` says when i386 programs with safe handlers must not have 0x400.
  p-(if l.options.machine != .i386 || l.options.job.safe then p &&& 0x400 else 0)-(if p &&& 0x40 = 0 then p &&& 0x20 else 0)-(if l.options.library || l.options.job.style == .gnu then p &&& 0x8000 else 0)

/-- GNU ld makes up an address for each DLL. A program that cannot use addresses above 2 GiB may be below that at once. -/
def Base (found : Nat) : Prop :=
  found = l.options.job.base ∨
    l.options.library = false ∧ l.options.based = false ∧ l.options.job.large = some false ∧ found = 0x400000 ∨ l.options.library = true ∧ l.options.based = false ∧ l.options.job.style = .gnu

instance (n : Nat) : Decidable (l.Base n) := inferInstanceAs (Decidable (_ ∨ _))

/-- Linkers have different defaults for the stack. -/
def Stack (found : Nat × Nat) : Prop :=
  found = l.options.job.stack ∨ l.options.job.stack = l.options.job.style.job.stack ∧ found = (0x100000,0x1000)

/-- The subsystem of a DLL only matters if it asks for one that programs do not have. -/
def Subsystem (found : Nat) : Prop :=
  some found = l.options.job.subsystem ∨ l.options.library = true ∧ found ∈ [2,3] ∧ l.options.job.subsystem.any [2,3].contains = true

instance (n : Nat × Nat) : Decidable (l.Stack n) := inferInstanceAs (Decidable (_ ∨ _))
instance (n : Nat) : Decidable (l.Subsystem n) := inferInstanceAs (Decidable (_ ∨ _))

/-- The exception handlers of i386 code that objects register, as far as they are in the image. -/
def handlers (im : Image) : List Nat :=
  (List.range l.resolved.files.size).flatMap fun f => ((l.object? f).map (·.handlers.toList)).getD [] |>.filterMap fun k =>
    match l.referent f k with
    | .ok (.place t offset) => l.reach im f k t offset
    | _ => none

/-- The load configuration of the inputs has no field for the list of handlers: it is older than the list, or has something else there. Windows then
finds no list, and allows every handler. -/
def unlisted : Bool :=
  match l.named l.config with
  | .ok (.place (.part f n) offset) => (l.section? f n).any fun s => !s.fixups.any fun q => q.offset == offset+64 && l.lists f q
  | _ => false

/-- Windows calls the handlers, unless the program asks for no such list or the load configuration has no
place for it, or is left out (`Link.unconfigured`). -/
def Handled (x : Output) (im : Image) : Prop :=
  l.options.machine = .i386 → l.options.job.safe = true →
    (l.named l.config).toOption.isNone = true ∨ (l.unconfigured = true ∧ (x.view.directory 10).1 = 0) ∨
    (l.unlisted = true ∧ x.handlers = [] ∧ x.view.protections &&& 0x400 = 0) ∨
    ∀ a ∈ l.handlers im, x.view.protections &&& 0x400 = 0 ∧ a ∈ x.handlers

instance (x : Output) (im : Image) : Decidable (l.Handled x im) := inferInstanceAs (Decidable (_ → _ → _))

/-- The resources of an object file, which has a whole directory in its `.rsrc` sections. -/
def resourcesIn (o : ObjectFile) : Result (List Stocked) := do
  let parts := (o.sections.toList.zipIdx.filter fun p => (p.1.name == ".rsrc" || p.1.name.startsWith ".rsrc$") && p.1.size != 0).mergeSort fun p q =>
    decide (p.1.name < q.1.name) || p.1.name == q.1.name && decide (p.2 ≤ q.2)
  if parts.isEmpty then return []
  let mut starts : HashMap Nat Nat := {}
  let mut size := 0
  for (s,n) in parts do
    starts := starts.insert n (up 8 size)
    size := up 8 size+s.size
  let fill := fun n (b : ByteArray) => b ++ (⟨Array.replicate (n-b.size) 0⟩ : ByteArray)
  let mut bytes := fill size .empty
  for (s,n) in parts do
    let start := starts.getD n 0
    let mut data := fill s.size s.data
    for q in s.fixups do
      let some r ← l.rule? q | continue
      require (r.formula == .rva || r.formula == .offset) s!"{o.path}: unexpected relocation in {s.name}"
      let some t := o.symbols[q.target]? | throw s!"{o.path}: relocation without a symbol"
      let some to := (match t.location with | .inside k => starts[k]? | _ => none) |
        throw s!"{o.path}: {s.name} leads to {t.name}"
      let v := (to+t.value+Elf.number data q.offset 4 : Int)+q.addend
      data := data.extract 0 q.offset ++ le 4 (v%2^32).toNat ++ data.extract (q.offset+4) data.size
    bytes := bytes.extract 0 start ++ data ++ bytes.extract (start+s.size) size
  let m : Memory := ⟨bytes,l.options.machine,0,size,#[⟨"",0,size,0,size,true,false,false⟩],#[],false,{}⟩
  m.stock (← m.checkResourcesAt 0 size)

def resources : Result (List Stocked) := do
  return (← l.resolved.files.toList.mapM fun
    | .object o => label o.path (resourcesIn l o)
    | .import _ => .ok []).flatten

/-- MinGW gives every program a manifest without a language, which any other replaces. -/
def _root_.PeLink.Meaning.ResourceKey.replaced (k : ResourceKey) (all : List Stocked) : Bool :=
  k.type == .id 24 && k.language == .id 0 && all.any fun r => r.key.type == k.type && r.key.name == k.name && r.key != k

/-- The sixteen strings of a block, as UTF-16 units. None if the block is not exactly that. -/
def strings : Nat → List UInt8 → Option (List (List UInt8))
  | 0, [] => some []
  | n+1, a :: b :: rest => do
    let size := 2*(a.toNat+256*b.toNat)
    if rest.length < size then none else return rest.take size :: (← strings n (rest.drop size))
  | _, _ => none

/-- A block of strings has those of all `parts`, each in its place, and no others. Two different strings with one number can't be joined. -/
def Joined (parts : List (List UInt8)) (block : List UInt8) : Prop :=
  ∃ ss ∈ strings 16 block, ∃ pss ∈ parts.mapM (strings 16), ∀ i < 16, (∀ ps ∈ pss, ps.getD i [] = [] ∨ ps.getD i [] = ss.getD i []) ∧
    (ss.getD i [] = [] ∨ ∃ ps ∈ pss, ps.getD i [] = ss.getD i [])

instance (parts : List (List UInt8)) (block : List UInt8) : Decidable (Joined parts block) := inferInstanceAs (Decidable (∃ _ ∈ _, _))

/-- `found` has every resource of `all`, and nothing else. GNU ld joins blocks of strings (type 6) from several files. LLD and its followers
write no code page, which nothing in Windows is known to read, so only GNU ld has to keep it. -/
def Stocks (all found : List Stocked) : Prop :=
  (∀ r ∈ all, (∃ f ∈ found, f.key = r.key) ∨ r.key.replaced all = true) ∧ ∀ f ∈ found,
    (∃ r ∈ all, r.key = f.key ∧ r.data = f.data ∧ (l.options.bfd = true → r.codePage = f.codePage)) ∧
        (f.key.type = .id 6 → ∀ r ∈ all, r.key = f.key → r.data = f.data) ∨
      l.options.bfd = true ∧ f.key.type = .id 6 ∧ (∃ r ∈ all, r.key = f.key ∧ r.codePage = f.codePage) ∧
        Joined ((all.filter (·.key = f.key)).map (·.data)) f.data

instance (a b : List Stocked) : Decidable (l.Stocks a b) := inferInstanceAs (Decidable (_ ∧ _))

/-- Code that the program can write to comes from the inputs, or from `/merge`. -/
def Guarded (x : Output) : Prop :=
  (∃ r ∈ x.view.regions.toList, r.write = true ∧ r.execute = true) →
    l.options.job.merges.isEmpty = false ∨
    (l.resolved.files.any fun
      | .object o => o.sections.any fun s => s.flags &&& 0xa0000000 == 0xa0000000
      | .import _ => false) = true

/-- Programs that are linked with the import library ask for a DLL by this name. -/
def title : Option String :=
  let file := l.options.job.out.map fun path => (path.splitOn "/").getLastD path
  -- Only GNU ld takes the name in the definition file if the command names the file.
  if l.options.bfd then l.options.title <|> file else file <|> l.options.title

def Titled (x : Output) : Prop :=
  match x.view.exportName, l.title with
  | some found, some name => found = name
  | _, _ => True

instance (x : Output) : Decidable (l.Guarded x) := inferInstanceAs (Decidable (_ → _))
instance (x : Output) : Decidable (l.Titled x) := by unfold Titled; split <;> infer_instance

/-- The oldest version of Windows that takes the file. -/
def _root_.PeLink.Meaning.Output.version (x : Output) : Nat × Nat :=
  (Elf.number x.bytes (optional x.bytes+48) 2,Elf.number x.bytes (optional x.bytes+50) 2)

/-- Linkers have different defaults for each of the two numbers, and none asks for a newer Windows than here. -/
def Version (found : Nat × Nat) : Prop :=
  let asked := l.options.job.version
  let usual := l.options.job.style.job.version
  (found.1 = asked.1 ∨ asked.1 = usual.1 ∧ found.1 < asked.1) ∧ (found.2 = asked.2 ∨ asked.2 = usual.2)

instance (n : Nat × Nat) : Decidable (l.Version n) := inferInstanceAs (Decidable (_ ∧ _))

/-- What the headers have to say. -/
structure Headed (x : Output) : Prop where
  machine : x.view.machine = l.options.machine
  library : x.view.library = l.options.library
  base : l.Base x.view.base
  subsystem : l.Subsystem x.view.subsystem
  protections : l.protections x.view.protections = l.protections l.options.job.protections
  fixed : x.view.fixed = l.options.job.fixed
  stack : l.Stack x.view.stack
  heap : x.view.heap = l.options.job.heap
  version : l.Version x.version
  /-- IMAGE_FILE_LARGE_ADDRESS_AWARE: the program can use addresses above 2 GiB. -/
  large : x.view.characteristics.testBit 5 = l.options.job.large.getD (l.options.machine.width == 8)

instance (x : Output) : Decidable (l.Headed x) :=
  decidable_of_iff (x.view.machine = l.options.machine ∧ x.view.library = l.options.library ∧ l.Base x.view.base ∧
      l.Subsystem x.view.subsystem ∧ l.protections x.view.protections = l.protections l.options.job.protections ∧
      x.view.fixed = l.options.job.fixed ∧ l.Stack x.view.stack ∧ x.view.heap = l.options.job.heap ∧
      l.Version x.version ∧ x.view.characteristics.testBit 5 = l.options.job.large.getD (l.options.machine.width == 8))
    ⟨fun ⟨a,b,c,d,e,f,g,h,i,j⟩ => ⟨a,b,c,d,e,f,g,h,i,j⟩,fun ⟨a,b,c,d,e,f,g,h,i,j⟩ => ⟨a,b,c,d,e,f,g,h,i,j⟩⟩

/-- Memory that the system or the startup code writes or gives a meaning, and that the
inputs do not account for: slots, base relocations, corrections, the functions of exception rows and handlers. -/
def strays (x : Output) (im : Image) (rows : List (Nat × Nat × Nat)) : List Span :=
  let moving := l.moving x im
  let corrected := l.corrected im
  let handlers := l.handlers im
  let rows := HashSet.ofList rows
  let w := x.view.machine.width
  (x.view.imports.toList.flatMap fun m => m.slots.toList.map fun s => ⟨s.1,w,.system⟩) ++
    ((x.view.relocations.toList.filter fun r => !moving.contains r.1 && !x.imports.contains r.1).map fun r => ⟨r.1,w,.system⟩) ++
    ((im.corrections.filter fun c => !corrected.contains c.2.1).map fun c => ⟨c.2.1,c.2.2/8,.system⟩) ++
    ((x.view.unwind.toList.filter fun u => !rows.contains (rowKey x.view.machine u)).map fun u => ⟨u.start,u.stop-u.start,.system⟩) ++
    ((x.handlers.filter (!handlers.contains ·)).map (⟨·,1,.system⟩))

/-- Whether section `n` of file `f` has thread-local data that linkers put into the template. -/
def threadLocal (f n : Nat) (s : Section) : Bool :=
  tableName l.options.job s.name == ".tls" && listed l.options.job s.name && !(s.dropped || !l.options.bfd && (s.discardable || s.flags &&& 0x20000000 != 0)) && !(l.object? f).any fun o => l.resolved.discarded f o n

/-- The thread-local section and the offset there to which the pointer at `at_` of section `s` of file `f` leads. -/
def leads (f : Nat) (s : Section) (at_ : Nat) : Option (Nat × Nat × Nat) := do
  let q ← s.fixups.toList.find? (·.offset == at_)
  let .ok (some rule) := l.rule? q | none
  let .ok (.place (.part g m) o) := l.referent f q.target | none
  let t ← l.section? g m
  let v := (o : Int)+q.addend+rule.field.read (Elf.number s.data at_ l.options.machine.width)
  if (t.name == ".tls" || t.name.startsWith ".tls$") = true ∧ rule.formula = .address ∧ (rule.field matches .bytes ..) = true ∧ rule.field.width = l.options.machine.width ∧ l.threadLocal g m t = true ∧ 0 ≤ v ∧ v ≤ t.size then some (g,m,v.toNat) else none

/-- Where the template starts and ends in the inputs (not in a `.tls.NAME`, whose alignment Bald and GNU ld don't count), if the first two fields of `_tls_used` lead to thread-local data. -/
def template : Option ((Nat × Nat × Nat) × (Nat × Nat × Nat)) := do
  let .ok (.place (.part f n) offset) := l.named l.threads | none
  let s ← l.section? f n
  return (← l.leads f s offset,← l.leads f s (offset+l.options.machine.width))

/-- Whether a section of `.tls` belongs in the template. A program can define `_tls_used` itself, and leave out what the inputs have before
the start or behind the end. No linker makes such data work. -/
def within (ms : List Member) (m : Member) : Bool :=
  match l.template with
  | none => m.section_.size != 0
  | some (a,b) =>
    let is := fun (p : Member) (c : Nat × Nat × Nat) => p.file == c.1 && p.number == c.2.1
    (if is m a then a.2.2 == 0 else !ms.any fun s => is s a && l.before ".tls" m s) &&
      if is m b then decide (m.section_.size ≤ b.2.2+l.options.machine.width) else !ms.any fun e => is e b && l.before ".tls" e m

/-- Every thread's copy of the template has a part at a good address, and offsets into the template
start where it does (`Output.origin`). GNU ld gives no alignment, and then a copy has that of the heap. -/
def Threaded (x : Output) (p : Member × Nat) : Prop :=
  let w := x.view.machine.width
  x.view.tls.any fun t => decide (t.start ≤ p.2 ∧ p.2+p.1.section_.size ≤ t.stop+t.zeros+w ∧
    (l.align p.1.section_ ≤ t.align ∨ l.align p.1.section_ ≤ 2*w ∧ x.number? ((x.view.directory 9).1+4*w+4) 4 = some 0))

instance (x : Output) (p : Member × Nat) : Decidable (l.Threaded x p) := inferInstanceAs (Decidable (_ = true))

/-- The addresses of a table's members in the image. -/
def _root_.PeLink.Meaning.Image.places (im : Image) (ms : List Member) : List (Member × Nat) :=
  ms.filterMap fun m => (im.at (.part m.file m.number)).map (m,·)

end Link

/-- The file `x` is the program of the link `l`, with things where `im` says. -/
structure Preserves (l : Link) (x : Output) (im : Image) : Prop where
  headed : l.Headed x
  guarded : l.Guarded x
  titled : l.Titled x
  entry : match l.entry with
    | none => x.view.entry = none
    | some name => ∃ t offset, l.named name = .ok (.place t offset) ∧ (im.reach t offset).isSome = true ∧ im.reach t offset = x.view.entry
  placed : ∀ t a, im.at t = some a → l.Placed x im t a
  routed : ∀ p ∈ im.routes.toList, l.Routed x im p.1 p.2
  /-- Where the startup code finds its list of corrections, `Made` says what is on it. -/
  corrected : im.corrections ≠ [] → (im.at (.made (l.options.machine.decorate listStart))).isSome = true
  /-- No field is corrected twice. -/
  once : (im.corrections.map fun c => (c.2.1,c.2.2/8)).Pairwise Apart
  rows : ∃ rows, l.rows x im = .ok rows ∧ (∀ r ∈ rows, x.rows.contains r = true) ∧
    (im.place.toList.filterMap (l.span? im) ++ im.jumps x.view.machine ++ l.strays x im rows).Pairwise Compatible
  tables : ∀ t ∈ (l.tables im).toList, (∃ m ∈ t.2, (im.at (.part m.file m.number)).isSome = true) →
    ∃ places, l.Listed x im t.1 t.2 places
  threaded : l.threadless = false → ∀ p ∈ im.places ((l.tables im).getD ".tls" []), l.within ((l.tables im).getD ".tls" []) p.1 = true → l.Threaded x p
  handled : l.Handled x im
  threads : l.Directed x im 9 l.threads
  config : l.Directed x im 10 l.config ∨ l.unconfigured = true ∧ (x.view.directory 10).1 = 0
  /-- Windows finds the same resources. -/
  resources : ∃ all, l.resources = .ok all ∧ l.Stocks all x.resources
  exported : (∀ a ∈ l.asked, ∃ e ∈ x.view.exports.toList, l.Serves im e a) ∧ ∀ e ∈ x.view.exports.toList, l.Asked im e

end PeLink.Meaning
