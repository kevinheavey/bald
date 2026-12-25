import RelrMapping
import SystemLinkMachine

/-! The first half of what the layout owes: output sections with their places in memory and in the file, and the program headers.
`ImageStage` has the contents of the sections and the names of the linker. This module needs little of the reference, so that proofs about Bald's Rust can use it. -/
namespace SystemLink.Stages
open Relr

/-- When the contents of a place can change after the file is mapped. -/
inductive Change where
  /-- Never. The program cannot write there. -/
  | never
  /-- Only until the program starts. The loader writes there, and constructors are data of this kind too. -/
  | early
  /-- At any time. -/
  | always
  /-- It has to be writable at the start, and nobody asks for more. -/
  | free
  deriving DecidableEq, Repr, Inhabited

structure LayoutRoom where
  name : String
  size : Nat
  align : Nat
  code : Bool := false
  /-- It has no bytes in the inputs, only a size. -/
  zero : Bool := false
  thread : Bool := false
  note : Bool := false
  change : Change := .never
  /-- It has merged constants, which no `Piece` stands for. -/
  pool : Bool := false
  /-- As many bytes at its start are like `free`: the words before the lazily bound slots. -/
  head : Nat := 0
  deriving Repr, Inhabited

/-- `.tbss` has no memory in the image. Each thread gets its own copy. -/
def LayoutRoom.ghost (r : LayoutRoom) : Bool := r.zero && r.thread

/-- What the command says about the layout. -/
structure Setting where
  /-- A library, whose headers nobody has to find in memory. -/
  shared : Bool
  /-- The loader chooses the address. -/
  moves : Bool
  /-- `-z max-page-size`, a power of two. -/
  page : Nat
  relro : Bool
  /-- The loader binds all functions at the start. -/
  now : Bool
  /-- `-z rodynamic`: the loader does not write to the dynamic section. -/
  still : Bool := false
  /-- Whether the program asks for a stack with code, if the inputs say so for the whole program. -/
  stack : Option Bool

/-- What the linker adds to the inputs. The sizes come from the stages for slots and for dynamic tables. -/
inductive Table where
  | interpreter | dynamic | symbols | strings | hashes | gnuHashes | versions | needs | defines
  | relocations | packed | callRelocations | startupRelocations
  /-- Words that the loader fills in before the program starts, and those for functions that it can bind later. -/
  | words | callWords
  /-- The words in front of `callWords` if there is nothing to call. -/
  | reserved
  /-- Words for the results of the resolvers of this file. -/
  | resolverWords
  | callCode | lazyCode | resolverCode
  /-- A variable of a library that lives in the program. There is one entry for each variable. -/
  | copy | constantCopy
  | properties | identity | frames | frameIndex
  deriving DecidableEq, Repr, Inhabited

namespace Table

def code (t : Table) : Bool := t matches .callCode | .lazyCode | .resolverCode

def zero (t : Table) : Bool := t matches .copy

def note (t : Table) : Bool := t matches .properties | .identity

def change (s : Setting) : Table → Change
  | .dynamic => if s.still then .never else .early
  | .words | .constantCopy => .early
  | .callWords => if s.now then .early else .always
  | .copy => .always
  | .reserved | .resolverWords => .free
  | _ => .never

/-- Three words before the slots belong to the loader, which writes them before the program starts. -/
def head (s : Setting) (t : Table) : Nat := if t == .callWords && !s.now then 24 else 0

/-- The type of the program header that leads to it. -/
def header : Table → Option Nat
  | .dynamic => some 2
  | .interpreter => some 3
  | .properties => some 0x6474e553
  | .frameIndex => some 0x6474e550
  | _ => none

end Table

/-- A slot or table with its size and alignment. -/
structure Extra where
  table : Table
  size : Nat
  align : Nat
  deriving DecidableEq, Repr, Inhabited

/-- The place of a room. Its size can grow by padding. -/
structure Place where
  addr : Nat
  offset : Nat
  size : Nat
  deriving Repr, Inhabited

/-- A program header with its flags and alignment, as `View.access` has it. -/
abbrev Header := Mapping.Segment × Nat × Nat

/-- The rooms in memory and in the file. -/
structure LayoutImage where
  places : Array Place
  headers : List Header
  /-- The end of what the loader needs of the file. -/
  finish : Nat
  /-- The thread pointer less the address at which the image is, for the first copy of the thread-local data. Only programs know it. -/
  pointer : Nat

namespace LayoutImage
variable (q : Setting) (rooms : Array LayoutRoom) (i : LayoutImage)

def loads : List Header := i.headers.filter (·.1.kind == 1)

/-- The rooms with their places. -/
def all : List (LayoutRoom × Place) := rooms.toList.zip i.places.toList

/-- Those with memory in the image. -/
def solid : List (LayoutRoom × Place) := (i.all rooms).filter fun (r,p) => p.size != 0 && !r.ghost

def threads : List (LayoutRoom × Place) := (i.all rooms).filter fun (r,p) => p.size != 0 && r.thread

/-- One load segment has these bytes in memory. -/
def holds (s : Mapping.Segment) (a n : Nat) : Bool := s.vaddr ≤ a && a+n ≤ s.vaddr+s.memsz

/-- They are in the file, too, from this offset on. -/
def stored (s : Mapping.Segment) (a n offset : Nat) : Bool := s.vaddr ≤ a && a+n ≤ s.vaddr+s.filesz && s.offset+(a-s.vaddr) == offset

/-- The bytes of the file that a room takes, if any. Zeros need some if the file goes on behind them. -/
def filed (r : LayoutRoom) (p : Place) : Option (Nat × Nat) :=
  if !r.zero then some (p.offset,p.size) else
    i.loads.findSome? fun (s,_) =>
      if s.vaddr ≤ p.addr && p.addr+p.size ≤ s.vaddr+s.filesz then some (s.offset+(p.addr-s.vaddr),p.size) else none

/-- The table of program headers, behind the ELF header. -/
def table : Nat × Nat := (64,56*i.headers.length)

/-- No two ranges share a byte. -/
def apart (l : List (Nat × Nat)) : Bool :=
  let l := (l.filter (·.2 != 0)).mergeSort fun s t => s.1 ≤ t.1
  (l.zip (l.drop 1)).all fun (s,t) => s.1+s.2 ≤ t.1

/-! ## The conditions -/

def kept : Bool := i.places.size == rooms.size && (i.all rooms).all fun (r,p) => if r.zero then r.size ≤ p.size else p.size == r.size

def aligned : Bool := (i.all rooms).all fun (r,p) => r.align != 0 && p.addr % r.align == 0

/-- The program and the loader have the access that they need, and nobody can write to what stays as it is. Constant zeros can
lie beside those of `.bss`. -/
def reachable : Bool := (i.solid rooms).all fun (r,p) =>
  let flags := 4 ||| (if r.change == .never then 0 else 2) ||| if r.code then 1 else 0
  (i.loads.any fun (s,f,_) => f &&& flags == flags && holds s p.addr p.size) &&
    (r.change != .never || r.zero || i.loads.all fun (s,f,_) => f &&& 2 == 0 || s.vaddr+s.memsz ≤ p.addr || p.addr+p.size ≤ s.vaddr)

def mapped : Bool := (i.solid rooms).all fun (r,p) => r.zero || i.loads.any fun (s,_) => stored s p.addr p.size p.offset

/-- The loader clears it, or the file has room for the zeros. -/
def cleared : Bool := (i.solid rooms).all fun (r,p) => !r.zero || i.loads.any fun (s,_) =>
  s.vaddr+s.filesz ≤ p.addr && p.addr+p.size ≤ s.vaddr+s.memsz || s.vaddr ≤ p.addr && p.addr+p.size ≤ s.vaddr+s.filesz

def separate : Bool := apart ((i.solid rooms).map fun (_,p) => (p.addr,p.size)) && apart ((i.threads rooms).map fun (_,p) => (p.addr,p.size))

/-- Writing one part of the file leaves the others alone, and the headers. No two segments show the same bytes. -/
def files : Bool := apart (i.loads.map fun (s,_) => (s.offset,s.filesz)) && apart ((0,64)::i.table::(i.solid rooms).filterMap fun (r,p) => i.filed r p)

/-- The template of the thread-local block holds the initialized data and then the zeros. -/
def block : Bool :=
  match i.headers.filter (·.1.kind == 7) with
  | [] => (i.threads rooms).isEmpty
  | [(t,_,align)] =>
    t.filesz ≤ t.memsz && align != 0 && t.vaddr % align == 0 &&
    (t.filesz == 0 || i.loads.any fun (s,_) => stored s t.vaddr t.filesz t.offset) &&
    ((i.threads rooms).all fun (r,p) => align % r.align == 0 &&
      if r.zero then t.vaddr+t.filesz ≤ p.addr && p.addr+p.size ≤ t.vaddr+t.memsz else t.vaddr ≤ p.addr && p.addr+p.size ≤ t.vaddr+t.filesz) &&
    (q.shared || i.pointer == Machine.x86.threadPointer t.vaddr t.memsz align)
  | _ => false

def noted : Bool := (i.solid rooms).all fun (r,p) => !r.note || i.headers.any fun (s,_) =>
  s.kind == 4 && s.vaddr ≤ p.addr && p.addr+p.size ≤ s.vaddr+s.filesz

/-- The types of the headers that lead to one table: the dynamic section, the interpreter, the processor features and the index
of the unwind records. -/
def leading : List Nat := [2,3,0x6474e553,0x6474e550]

/-- Each of these headers is there if its table is, and describes that. The loader only believes the note with the
features if a header for notes with the same alignment contains it. `lead` names the room of each such table. -/
def special (lead : List (Nat × Nat)) : Bool := leading.all fun kind =>
  match i.headers.filter (·.1.kind == kind), (lead.filter (·.1 == kind)).filterMap fun (_,k) => i.places[k]? with
  | [], places => places.all (·.size == 0)
  | [(s,_,align)], [p] => s.vaddr == p.addr && s.filesz == p.size && s.memsz == p.size && s.offset == p.offset &&
      (kind != 0x6474e553 || align == 8 && i.headers.any fun (n,_,a) => n.kind == 4 && a == 8 && n.vaddr ≤ s.vaddr && s.vaddr+s.filesz ≤ n.vaddr+n.filesz)
  | _, _ => false

/-- The pages that become read-only. -/
def sealed : Option (Nat × Nat) := (i.headers.find? (·.1.kind == 0x6474e552)).map fun (s,_) =>
  (s.vaddr/4096*4096,(s.vaddr+s.memsz)/4096*4096)

/-- They have all that only changes early and nothing that changes later. Without `-z relro` there are none. -/
def protected_ : Bool :=
  if !q.relro then i.sealed.isNone else
    (i.solid rooms).all fun (r,p) => match r.change with
      | .never | .free => true
      | .early => i.sealed.any fun (a,b) => a ≤ p.addr && p.addr+p.size ≤ b
      | .always => p.size ≤ r.head || i.sealed.all fun (a,b) => b ≤ a || p.addr+p.size ≤ a || b ≤ p.addr+r.head

/-- What the kernel and the startup code read. A program finds the table in its own memory. -/
def described : Bool :=
  let (at_,size) := i.table
  (q.shared || i.loads.any fun (s,_) => s.offset ≤ at_ && at_+size ≤ s.offset+s.filesz) &&
  -- glibc takes the load address of a program from the header for the headers.
  (q.shared || i.headers.all (·.1.kind != 3) || i.headers.any (·.1.kind == 6)) &&
  i.headers.all (fun (s,_) => ![2,3,4,6,0x6474e550,0x6474e553].contains s.kind || s.filesz == s.memsz) &&
  i.headers.all fun (s,_) => (s.kind != 6 || s.offset == at_ && s.filesz == size && i.loads.any fun (l,_) => stored l s.vaddr size at_) &&
    (s.kind != 0x6474e552 || i.loads.any fun (l,f,_) => f &&& 2 != 0 && l.vaddr ≤ s.vaddr && s.vaddr+s.memsz ≤ (l.vaddr+l.memsz+4095)/4096*4096) &&
    (![4,0x6474e552].contains s.kind || s.filesz == 0 || i.loads.any fun (l,_) => stored l s.vaddr s.filesz s.offset)

/-- No segment is for both data and code. -/
def modest : Bool := i.loads.all fun (s,f,_) => s.memsz == 0 || f &&& 3 != 3 && f &&& 4 != 0

def stacked : Bool := q.stack.all fun code => i.headers.any (·.1.kind == 0x6474e551) &&
  i.headers.all fun (s,f,_) => s.kind != 0x6474e551 || (f &&& 1 == 1) == code

/-- Segments come in order, fit into the file and the address space, and have pages of their own. -/
def paged : Bool :=
  i.loads.all (fun (s,_) => s.offset % 4096 == s.vaddr % 4096 && s.filesz ≤ s.memsz && s.vaddr+s.memsz ≤ 2^47 &&
    (s.filesz == 0 || s.offset+s.filesz ≤ i.finish)) &&
  (i.loads.zip (i.loads.drop 1)).all fun ((s,_),(t,_)) => (s.vaddr+s.memsz+4095)/4096*4096 ≤ t.vaddr/4096*4096

/-- What glibc and Linux ask of the alignment that a segment states, and what a room needs from it if the image moves. -/
def stepped : Bool :=
  i.loads.all (fun (s,_,align) => align % 4096 == 0 && (List.range 64).any (align == 2^·) && s.vaddr % align == s.offset % align) &&
  (!q.moves || (i.solid rooms).all fun (r,p) => i.loads.all fun (s,_,align) => !holds s p.addr p.size || r.align ≤ 4096 || align % r.align == 0)

def single : Bool := [2,3,6,7,0x6474e551,0x6474e552,0x6474e553].all fun kind => (i.headers.filter (·.1.kind == kind)).length ≤ 1

/-- Each condition with its name. -/
def parts (lead : List (Nat × Nat)) : List (String × Bool) := [
  ("sizes",i.kept rooms),("alignment",i.aligned rooms),("access",i.reachable rooms),("stored bytes",i.mapped rooms),("zeros",i.cleared rooms),
  ("overlaps",i.separate rooms),("places in the file",i.files rooms),("thread-local block",i.block q rooms),("notes",i.noted rooms),
  ("tables with a header",i.special lead),("protection",i.protected_ q rooms),("program headers",i.described q),("permissions",i.modest),
  ("stack",i.stacked q),("pages",i.paged),("stated alignment",i.stepped q rooms),("repeated headers",i.single)]

end LayoutImage

end SystemLink.Stages
