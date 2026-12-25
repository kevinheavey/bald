import ImagePlaces
import SystemLinkMeaning

/-! What the layout owes to the later stages, for every kind of x86-64 output: static and dynamic programs, PIEs and
shared libraries. `LayoutInput` is what it gets: input sections, and the slots and tables of the linker with their sizes. It
answers with a `LayoutResult`: rooms, which are output sections, the places of the contents in them, and the places of the rooms in memory and in
the file, with the program headers.

Nothing here says which rooms there have to be, where a linker puts them, or in which order, except where the loader or the program can see it. All is
computed, so [the test](image_stage.py) runs it on the layouts of Bald. -/
namespace SystemLink.Stages
open Relr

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
      -- Large data can follow the zeros, and GNU ld has no name for its end. The names stand before `.bss` even if an input stores bytes there.
      (r.change == .never || r.zero || r.thread || r.name == ".ldata" || r.name == ".bss" || p.addr+p.size ≤ a) && (r.name != ".bss" || a ≤ p.addr)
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
  /-- Bald numbers sections in 32 bits. -/
  complete : ∀ x, usual x → x.load < 2^40 → x.parts.length+x.extras.length+x.names.length < 2^31 → (layout x).isSome

end SystemLink.Stages
