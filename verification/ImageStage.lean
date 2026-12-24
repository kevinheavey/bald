import SystemLinkMeaning

/-! What the layout owes to the later stages, for every kind of x86-64 output: static and dynamic programs, PIEs and
shared libraries. `LayoutInput` is what it gets: input sections, and the slots and tables of the linker with their sizes. It
answers with a `LayoutResult`: rooms, which are output sections, the places of the contents in them, and the places of the rooms in memory and in
the file, with the program headers.

Nothing here says which rooms there have to be, where a linker puts them, or in which order, except where the loader or the program can see it. All is
computed, so [the test](image_stage.py) runs it on the layouts of Bald. -/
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
features if a second header has the same place and alignment. `lead` names the room of each such table. -/
def special (lead : List (Nat × Nat)) : Bool := leading.all fun kind =>
  match i.headers.filter (·.1.kind == kind), (lead.filter (·.1 == kind)).filterMap fun (_,k) => i.places[k]? with
  | [], places => places.all (·.size == 0)
  | [(s,_,align)], [p] => s.vaddr == p.addr && s.filesz == p.size && s.memsz == p.size && s.offset == p.offset &&
      (kind != 0x6474e553 || align == 8 && i.headers.any fun (n,_,a) => n.kind == 4 && a == 8 && n.vaddr == s.vaddr && n.filesz == s.filesz)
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
  (i.loads.zip (i.loads.drop 1)).all fun ((s,_),(t,_)) => alignUp (s.vaddr+s.memsz) 4096 ≤ t.vaddr/4096*4096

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

/-! ## Contents of the rooms -/

/-- An input section that keeps its contents in one piece, or a tentative definition. Merged constants and unwind records are not
among these. -/
structure LayoutPart where
  file : Nat
  /-- Its number in the file. -/
  index : Nat
  /-- The command names the file itself. -/
  named : Bool
  name : String
  size : Nat
  align : Nat
  code : Bool
  writes : Bool
  zero : Bool
  thread : Bool
  note : Bool
  /-- The section of the file that `SHF_LINK_ORDER` names. -/
  owner : Option Nat := none
  deriving DecidableEq, Repr, Inhabited

structure Piece extends LayoutPart where
  room : Nat
  offset : Nat
  deriving Repr, Inhabited

namespace LayoutRooms
variable (q : Setting) (rooms : Array LayoutRoom) (ps : List Piece) (es : List (Extra × Nat × Nat))

/-- How it can change. Of data that the program can write, only some is for the time before it starts (`Case.settled`). -/
def change (p : LayoutPart) : Change :=
  let name := outputName p.name
  if !p.writes then .never else
    if p.thread || [".preinit_array",".init_array",".fini_array",".data.rel.ro",".jcr"].contains name then .early else .always

def fits : Bool := ps.all fun p => (rooms[p.room]?).any fun r =>
  p.align != 0 && r.align % p.align == 0 && p.offset % p.align == 0 && p.offset+p.size ≤ r.size

/-- Constants can be in a room that changes, if a section of the same name asks for that, even an empty one. -/
def drawn (p : Piece) (r : LayoutRoom) : Bool := !p.writes && ps.any fun s =>
  s.room == p.room && outputName s.name == outputName p.name && s.writes && change s.toLayoutPart == r.change

def alike : Bool := ps.all fun p => p.size == 0 || (rooms[p.room]?).any fun r =>
  (!p.code || r.code) && (p.zero || !r.zero) && p.thread == r.thread && (!p.note || r.note) && (change p.toLayoutPart == r.change || drawn ps p r) && r.head == 0

/-- Each slot or table has room for all of it, and the room is what the table asks for. -/
def seated : Bool := es.all fun (e,k,offset) => (rooms[k]?).any fun r => let t := e.table
  e.align != 0 && r.align % e.align == 0 && offset % e.align == 0 && offset+e.size ≤ r.size && (e.size == 0 ||
    t.code == r.code && (t.zero || !r.zero) && !r.thread && (!t.note || r.note) && t.change q == r.change &&
      (r.head == 0 || t.head q == r.head && offset == 0)) &&
    (t.header.isNone || offset == 0 && e.size == r.size)

/-- The parts of a room in order. Empty ones do not count. -/
def row (k : Nat) : List Piece := (ps.filter fun p => p.room == k && p.size != 0).mergeSort fun p s => p.offset ≤ s.offset

def separate : Bool := (List.range rooms.size).all fun k =>
  LayoutImage.apart ((row ps k).map (fun p => (p.offset,p.size)) ++ es.filterMap fun (e,n,offset) => if n == k then some (offset,e.size) else none)

/-- They fill this part of a room, without gaps besides those for alignment. -/
def fills (l : List Piece) (start stop : Nat) : Bool :=
  (l.foldl (fun (at_ : Option Nat) p => do
    guard (p.offset == alignUp (← at_) p.align)
    return p.offset+p.size) (some start)) == some stop

/-- The command decides that `p` comes before `s`. -/
def ordered (p s : Piece) : Bool := if p.file == s.file then p.index < s.index else p.file < s.file && p.named && s.named

/-- No later part should come first. -/
def inTurn (before : Piece → Piece → Bool) : List Piece → Bool
  | [] => true
  | p::rest => rest.all (!before · p) && inTurn before rest

/-- All parts with these names are in one room with that name, and nothing else is there. No other room has the name. -/
def whole (name : String) (holds : List Piece → LayoutRoom → Bool) : Bool :=
  let own := ps.filter fun p => p.size != 0 && outputName p.name == name
  match own with
  | [] => true
  | p::_ => own.all (·.room == p.room) && (rooms.toList.filter (·.name == name)).length ≤ 1 && (rooms[p.room]?).any fun r => r.name == name &&
      let l := row ps p.room
      l.length == own.length && holds l r

/-- Constructors and destructors run by priority, then in the order of the command. -/
def constructors : Bool := [".preinit_array",".init_array",".fini_array"].all fun name => whole rooms ps name fun l r =>
  fills l 0 r.size && inTurn (fun p s => priority p.name < priority s.name ||
    priority p.name == priority s.name && (p.name == s.name || priority s.name == 65536) && ordered p s) l

/-- The program runs from each piece of `.init` and `.fini` to the next. -/
def routines : Bool := [".init",".fini"].all fun name => whole rooms ps name fun l _ => inTurn ordered l

/-- A name for which `__start_x` and `__stop_x` are symbols of C. -/
def spoken (name : String) : Bool := match name.toList with
  | [] => false
  | c::rest => (c.isAlpha || c == '_') && rest.all fun c => c.isAlphanum || c == '_'

/-- GCC's startup files walk these tables between symbols of their own, so the parts lie together in the order of the link. -/
def walked : Bool := [".tm_clone_table",".ctors",".dtors",".jcr"].all fun name =>
  match ps.filter (·.name == name) with
  | [] => true
  | p::rest => (p::rest).all (·.room == p.room) && fills (p::rest) p.offset (((p::rest).getLast?.map fun s => s.offset+s.size).getD 0)

def parts : List (String × Bool) := [
  ("places in the rooms",fits rooms ps),("kinds of rooms",alike rooms ps),("slots and tables",seated q rooms es),("overlaps in the rooms",separate rooms ps es),
  ("constructors",constructors rooms ps),("startup routines",routines rooms ps),("startup tables",walked ps)]

end LayoutRooms

/-! ## The claim -/

structure LayoutInput where
  setting : Setting
  parts : List LayoutPart
  extras : List Extra
  /-- The names that the linker defines and somebody uses. -/
  names : List String

/-- An upper bound for the size of the contents. -/
def LayoutInput.load (x : LayoutInput) : Nat := (x.parts.map fun p => p.size+p.align).sum + (x.extras.map fun e => e.size+e.align).sum

structure LayoutResult where
  rooms : Array LayoutRoom
  /-- The places of the parts, in their order. -/
  pieces : List Piece
  /-- The room of each slot and table, and the offset there. -/
  seats : List (Nat × Nat)
  image : LayoutImage
  /-- The values of the names of the linker. -/
  names : List (String × Nat)

namespace LayoutResult
variable (x : LayoutInput) (l : LayoutResult)

/-- The rooms that have a program header of their own. -/
def lead : List (Nat × Nat) := (x.extras.zip l.seats).filterMap fun (e,k,_) => e.table.header.map (·,k)

/-- The address of a piece. -/
def address (s : Piece) : Nat := (l.image.places[s.room]!).addr+s.offset

/-- The address of the section that a piece describes. -/
def owner (s : Piece) : Option Nat := s.owner.bind fun n => (l.pieces.find? fun t => t.file == s.file && t.index == n).map l.address

/-- The start and the end of a room that C can name enclose its parts, in the order of the command or of the sections that they describe.
Such a room has nothing else. -/
def ranges : Bool := ((l.pieces.map (outputName ·.name)).filter LayoutRooms.spoken).eraseDups.all (fun name =>
  LayoutRooms.whole l.rooms l.pieces name fun row r => r.pool || (row.head?.bind fun s => l.image.places[s.room]?).any fun p => LayoutRooms.fills row 0 p.size &&
    if row.any fun s => (l.owner s).isSome then (row.zip (row.drop 1)).all fun (s,t) => (l.owner s).getD 0 ≤ (l.owner t).getD (2^64)
    else LayoutRooms.inTurn LayoutRooms.ordered row) &&
  (l.image.all l.rooms).all fun (r,p) => p.size == 0 || r.pool || !LayoutRooms.spoken r.name || l.pieces.any fun s => s.size != 0 && outputName s.name == r.name

/-- The place of a table, if it is there. -/
def seat (tables : List Table) : Option Place := (x.extras.zip l.seats).findSome? fun (e,k,_) =>
  if tables.contains e.table then l.image.places[k]? else none

/-- The place of the room with a name. -/
def called (name : String) : Option Place := ((l.image.all l.rooms).find? fun (r,p) => r.name == name && p.size != 0).map (·.2)

/-- The start and the end of a room, which are the same if it is not there. -/
def bounds (room : String) (start : Nat) (stop : Option Nat) : Bool := match l.called room with
  | some p => start == p.addr && stop.all (· == p.addr+p.size)
  | none => stop.all (· == start)

/-- Other names of the linker. -/
def known (name : String) (a : Nat) : Bool :=
  let solid := l.image.solid l.rooms
  let ends := fun (table : Option Place) (other : String) (stop : Bool) => match table with
    | some p => a == if stop then p.addr+p.size else p.addr
    | none => (l.names.lookup other).all (· == a)
  match name with
  | "_etext" | "etext" | "__etext" => solid.all fun (r,p) => !r.code || p.addr+p.size ≤ a
  | "_edata" | "edata" | "__bss_start" => solid.all fun (r,p) =>
      (r.change == .never || r.zero || r.thread || p.addr+p.size ≤ a) && (r.name != ".bss" || a ≤ p.addr)
  | "_end" | "end" => solid.all fun (_,p) => p.addr+p.size ≤ a
  | "_GLOBAL_OFFSET_TABLE_" => (l.seat x [.callWords,.reserved]).all (·.addr == a)
  | "_DYNAMIC" => a == ((l.seat x [.dynamic]).map (·.addr)).getD 0
  | "__ehdr_start" | "__executable_start" => l.image.loads.any fun (s,_) => s.offset == 0 && s.vaddr == a
  | "__GNU_EH_FRAME_HDR" => (l.seat x [.frameIndex]).any (·.addr == a)
  | "__rela_iplt_start" => ends (l.seat x [.startupRelocations]) "__rela_iplt_end" false
  | "__rela_iplt_end" => ends (l.seat x [.startupRelocations]) "__rela_iplt_start" true
  | "__preinit_array_start" => ends (l.called ".preinit_array") "__preinit_array_end" false
  | "__preinit_array_end" => ends (l.called ".preinit_array") "__preinit_array_start" true
  | "__init_array_start" => ends (l.called ".init_array") "__init_array_end" false
  | "__init_array_end" => ends (l.called ".init_array") "__init_array_start" true
  | "__fini_array_start" => ends (l.called ".fini_array") "__fini_array_end" false
  | "__fini_array_end" => ends (l.called ".fini_array") "__fini_array_start" true
  | _ => true

/-- Each name has the value that programs and startup code expect. -/
def named : Bool := l.names.map (·.1) == x.names && l.names.all fun (name,a) =>
  match name.dropPrefix? "__start_", name.dropPrefix? "__stop_" with
  | some s, _ => l.bounds s.toString a (l.names.lookup ("__stop_"++s.toString))
  | _, some s => match l.called s.toString with
    | some p => a == p.addr+p.size
    | none => true
  | none, none => l.known x name a

/-- What a later stage relies on, with a name for each part. -/
def conditions : List (String × Bool) :=
  ("contents",l.pieces.map (·.toLayoutPart) == x.parts && l.seats.length == x.extras.length) :: ("names of the linker",l.named x) :: ("section ranges",l.ranges) ::
  LayoutRooms.parts x.setting l.rooms l.pieces (x.extras.zip l.seats) ++ l.image.parts x.setting l.rooms (l.lead x)

/-- The layout has a right place for all contents. -/
def Serves : Prop := ∀ c ∈ l.conditions x, c.2 = true

end LayoutResult

/-- What stream 125 proves about the function that lays out an image, for the inputs of `usual` links. The bound is far beyond what
`Excused` allows. -/
structure LayoutClaim (layout : LayoutInput → Option LayoutResult) (usual : LayoutInput → Prop) : Prop where
  sound : ∀ x l, usual x → layout x = some l → l.Serves x
  complete : ∀ x, usual x → x.load < 2^40 → (layout x).isSome

end SystemLink.Stages
