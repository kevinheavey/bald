import SystemLinkMeaning
import SystemLinkSegments

/-! What a linker script asks for, besides what `Means` says about every link. The file has to be a run of the script: we go through the statements from
the top with a location counter, as the manual of GNU ld describes it. `Room` has what the linker chose on the way, since a script leaves some things open: how
large the linker's own tables and joined constants are, and where a section goes that the script doesn't name. An expression can read a name, an address or a
size that comes later. It then gets the one of the finished file.

See `Supported` for the fragment. The obligations below read physical addresses and padding from the file itself. -/
namespace SystemLink.Meaning
open Relr.Dynamic Scripted
open Relr.Dynamic.Script (Tree Later)

/-- What the linker chose at a statement, or for sections between two statements that the script doesn't name. -/
structure Room where
  /-- The name of a section that the script doesn't name. -/
  stray : Option String := none
  addr : Nat := 0
  align : Nat := 1
  /-- Where the location counter is behind each description of input sections, one for each in the statement. -/
  dots : List Nat := []
  /-- The input sections that no description takes, and that are here. -/
  more : List Member := []
  /-- The end of the section. -/
  stop : Nat := 0
  deriving Inhabited

/-- The whole run: a room for each statement and for each other section, the values that names and sections end up with, and the size of the headers. -/
structure Course where
  rooms : List Room
  final : Later
  headers : Nat

/-- The original fragment, before region and load constraints. -/
def Plain (src : Scripted.Source) : Bool := !src.adds && src.banks.isEmpty && src.headers.isNone && src.statements.all fun
  | .output o => o.load.isNone && o.bank.isNone && o.loadBank.isNone && o.storage == .ordinary
  | _ => true

namespace Case
variable (c : Case)

/-- The address of an input section that the file has in one piece. The linker orders tentative definitions as it likes. -/
def fixed (m : Member) : Option Nat := match m.piece with
  | .atom i => if whole (c.data i) && m.name != "COMMON" then (c.places.base[(c.program.atoms[i]!.file,(c.data i).index)]?) else none
  | _ => none

/-- The statements in order, with the sections that each description takes, by the rules of the script. No description takes those that come second.
Sections are in the order that they have in the file, unless the description sorts them. -/
def shares (src : Scripted.Source) : List Step × List Member :=
  let all := (membersOf c.plan #[]).toList.mergeSort fun a b => (c.fixed a).getD 0 ≤ (c.fixed b).getD 0
  let (steps,left) := Scripted.shares (tableOf src c.link.source.files []) .x86 c.options.static all.toArray
  (Scripted.settled c.options.starts src steps,(left.map (·.name)).eraseDups.flatMap fun n => left.filter (·.name == n))

/-- The command decides the order of these two. Sections that the file has besides the program are the last ones in the list, whatever their number. -/
def earlier (i j : Nat) : Bool :=
  let a := c.program.atoms[i]!
  let b := c.program.atoms[j]!
  if a.file == b.file then a.data.index < b.data.index else c.ordered i j

/-- The order of these sections is that of the inputs, as far as the command decides it. If they are sorted, that counts for sections of one name. Sections
that describe others (SHF_LINK_ORDER) follow the order of these. -/
def inputOrder (sorted : Bool) (ms : List Member) : Bool :=
  let atoms := ms.filterMap fun m => match m.piece, c.fixed m with | .atom i, some a => some (i,a) | _, _ => none
  let described := fun (i : Nat) => if (c.data i).flags &&& 0x80 == 0 then none else c.places.base[(c.program.atoms[i]!.file,(c.data i).link)]?
  inTurn (fun j i => match described j, described i with
    | some a, some b => a < b
    | _, _ => (!sorted || (c.data i).name == (c.data j).name) && c.earlier j i) atoms

/-- One section behind another, at the next address that suits it. It can be further away if `gap` says that something of the linker is in between, or behind
constants that the linker joined. `slack` is how much memory these can still take. -/
def packed (sub : Option Nat) (gap : Nat → Nat → Bool) : Nat × Nat → Member → Option (Nat × Nat) := fun (dot,slack) m => match c.fixed m with
  | none => some (dot,slack)
  | some a =>
    let next := alignUp dot (sub.getD m.align)
    if a == next then some (a+m.size,slack) else
    if next ≤ a && a % sub.getD m.align == 0 && (a ≤ next+slack || gap dot a) then some (a+m.size,slack-(a-next)) else none

/-- Sections in a row, from `dot` to `stop`. Joined constants of the whole output section can be where the first of them would be. -/
def packedTo (sub : Option Nat) (gap : Nat → Nat → Bool) (joined dot stop : Nat) (ms : List Member) : Bool :=
  let slack := if ms.any fun m => (c.fixed m).isNone then joined else 0
  (ms.foldlM (c.packed sub gap) (dot,slack)).any fun (last,slack) => last ≤ stop && (stop ≤ last+slack || gap last stop)

/-- The most memory that constants of these sections take after the linker joined them. -/
def roomFor (ms : List Member) : Nat := ((ms.filter fun m => (c.fixed m).isNone).map fun m => m.size+m.align).sum

/-- What only the linker writes. A description can name it. -/
def linkerMade : List String := reserved ++ [".plt.got",".iplt",".igot",".igot.plt",".rela.iplt",".rela.got",".rela.data",".rela.text",".rela.bss",".rela.init",".rela.ifunc",
  ".note.gnu.build-id",".note.gnu.property",".eh_frame",".data.rel.ro"]

/-- The linker can have put its own section of this name between these addresses. The first names also fit usual descriptions of input sections, such as `.data.*`, so
the file has to have such contents there. -/
def made (name : String) (a b : Nat) : Bool :=
  let table := fun (start size : Nat) => match c.view.tags.lookup start, c.view.tags.lookup size with
    | some s, some n => s < b && a < s+n
    | _, _ => false
  if name == ".data.rel.ro" then c.view.entries.any fun e => a ≤ e.site && e.site < b && c.view.machine.request e.code == some .copy else
  if name.startsWith ".rela." then table 7 8 || table 23 2 || c.places.startup.any fun (s,e) => s < b && a < e else
  if name == ".note.gnu.build-id" then c.options.buildId.isSome else
  if name == ".note.gnu.property" then c.view.segments.any fun s => s.kind == 0x6474e553 && a ≤ s.vaddr && s.vaddr < b else true

/-- A name that the program or the loader reads has the value of the script. -/
def agrees (name : String) (v : Nat) : Bool := (c.places.edge[name]?).all (· == v)

/-- A tentative definition is between these addresses. The linker orders them as it likes, so `packed` passes over them. -/
def within (a b : Nat) (m : Member) : Bool := match m.piece with
  | .atom i => m.name != "COMMON" || (c.places.base[(c.program.atoms[i]!.file,(c.data i).index)]?).all fun s => a ≤ s && s+m.size ≤ b
  | _ => true

/-- The constants of these sections that the linker joined are between these addresses. A section in one piece has no `spot`. -/
def joinedIn (a b : Nat) (ms : List Member) : Bool :=
  let those := ms.filterMap fun m => match m.piece with | .atom i => if mergeable (c.data i) then some (i,(c.program.atoms[i]!.file,(c.data i).index)) else none | _ => none
  those.isEmpty ||
    let known := Std.HashSet.ofList (those.map (·.2))
    let spots := c.places.spot.toList.filter fun ((s,_),_) => known.contains s
    let apart := Std.HashSet.ofList (spots.map (·.1.1))
    spots.all (fun (_,at_) => a ≤ at_ && at_ < b) &&
      those.all fun (i,s) => (c.places.base[s]?).all fun at_ => a ≤ at_ && (if apart.contains s then at_ else at_+(c.data i).size) ≤ b

/-- The linker's own contents that a description takes can be between these addresses. -/
def opened (s : Item) (a b : Nat) : Bool := match s with
  | .select s => linkerMade.any fun n => s.patterns.any (Script.Pattern.test n) && c.made n a b
  | _ => false

/-- Run one statement inside of an output section. -/
def inside (x : Context) (sub : Option Nat) (joined : Nat) (e : Relr.Dynamic.Script.Env) (dots : List Nat) : Item × Scripted.Part → Option (Relr.Dynamic.Script.Env × List Nat)
  | (_,.item (.assign a)) => do
    if a.provide && (e.symbols.lookup a.name).isSome then return (e,dots)
    let v ← value x e 1 a.value
    guard (if a.name == "." then e.dot ≤ v.1 else c.agrees a.name v.1)
    return (if a.name == "." then {e with dot := v.1} else define e a.name v,dots)
  | (_,.item (.check t _)) => do guard (← Scripted.holds x e 1 t); return (e,dots)
  | (_,.item (.bytes n t)) => do
    let v ← value x e.forData 1 t
    guard ((c.number e.dot n).any (· == v.1 % 2^(8*n)))
    return ({e with dot := e.dot+n},dots)
  | (s,.members ms) => do
    guard (c.packedTo sub (c.opened s) joined e.dot (← dots.head?) ms && c.inputOrder (s matches .select {keys := _::_, ..}) ms && ms.all (c.within e.dot (dots.headD 0)))
    return ({e with dot := dots.headD 0},dots.drop 1)
  | _ => some (e,dots)

/-- Restart the pattern at each hole. Only file-backed holes have bytes. -/
def painted (pattern : Array Nat) (a b : Nat) : Bool :=
  pattern.isEmpty || a == b || (c.near a (b-a)).any fun pos =>
    Id.run do
      for i in [:b-a] do
        if Relr.Elf.bytes c.bytes (pos+i) != Script.Fill.byte pattern i then return false
      return true

/-- With a fill in force we must distinguish padding from payload. Refuse
ambiguous gaps (merged inputs, COMMON or space for a linker table). -/
def padded (pattern : Array Nat) (a b : Nat) (ms : List Member) : Bool :=
  pattern.isEmpty || (ms.foldlM (init := a) fun dot (m : Member) => do
    if m.size == 0 && (c.fixed m).isNone then return dot
    let addr ← c.fixed m
    guard (c.painted pattern dot addr)
    return addr+m.size).any (· == b)

/-- Region selection uses the union of input flags. A data statement
gives an otherwise empty section file contents. -/
def request (o : Scripted.Output) (ms : List Member) : Script.Command :=
  {name := o.name, address := o.address, bank := o.bank, load := o.load, loadBank := o.loadBank
   flags := if ms.isEmpty then 3 else ms.foldl (fun f m => f ||| m.flags) 0
   nobits := ms.all (·.zero) && !o.items.any (· matches .bytes ..)}

/-- The same cursor and load coordinate for replay and for witness search. -/
def berth (x : Context) (e : Script.Env) (cmd : Script.Command) (al : Nat) : Option Script.Load.Target := do
  let addr ← match cmd.address with
    | some t => (value x e 1 t).map fun v => alignUp v.1 al
    | none => if e.banks.isEmpty then some (alignUp e.dot al) else Script.suggested e cmd al
  Script.Load.start e cmd addr al

/-- A section with a load coordinate must be in one LOAD at that
physical displacement. Initialized bytes must actually be in the file. -/
def loadedAt (t : Script.Load.Target) (n : Nat) (zero : Bool) : Bool :=
  c.view.physical.any fun (s,p) => s.kind == 1 && s.vaddr ≤ t.vma &&
    t.vma+n ≤ s.vaddr+(if zero then s.memsz else s.filesz) && p+t.vma == t.lma+s.vaddr

/-- Run the statement for an output section. It starts at the next address with the alignment that its contents ask for. What the linker writes
itself can ask for more, and thread-local storage starts with the largest alignment of all of it. -/
def output (x : Context) (e : Relr.Dynamic.Script.Env) (r : Room) (o : Scripted.Output) (parts : List Scripted.Part) : Option Relr.Dynamic.Script.Env := do
  let number := fun (t : Option Tree) => match t with | none => some none | some t => (value x e 1 t).map fun v => some v.1
  let sub ← number o.subalign
  let ms := (parts.flatMap fun | .members ms => ms | _ => []) ++ r.more
  let least := (ms.filter fun m => (c.fixed m).isSome).foldl (fun n m => max n (sub.getD m.align)) ((← number o.align).getD 1)
  let more := linkerMade.contains o.name || o.items.any (c.opened · r.addr r.stop) || ms.any fun m => m.tls || (c.fixed m).isNone
  let most := (c.program.atoms.toList.filter (·.data.tls)).foldl (fun n a => max n a.data.align) 4096
  guard (r.align == least || more && least < r.align && r.align ≤ most && 2^r.align.log2 == r.align)
  let cmd := request o ms
  let target ← berth x e cmd r.align
  guard (r.addr == target.vma)
  let made := fun (stop : Nat) => (o.name,(⟨r.addr,target.lma,stop-r.addr,r.align⟩ : Script.Section))::e.sections
  let start := {e with dot := r.addr, body := some o.name, sections := made r.addr}
  let (w,_,pattern) ← (o.items.zip parts).foldlM (init := (start,r.dots,(#[] : Array Nat))) fun (w,d,pattern) p => do
    let (next,ds) ← c.inside x sub (c.roomFor ms) w d p
    match p.2 with
    | .item (.fill t) =>
      let style ← Script.Fill.pattern w t
      return (next,ds,if cmd.nobits then #[] else style)
    | .item (.assign _) => guard (c.painted pattern w.dot next.dot)
    | .members inputs => guard (c.padded pattern w.dot next.dot inputs)
    | _ => pure ()
    return (next,ds,pattern)
  guard (c.padded pattern w.dot r.stop r.more)
  guard (c.packedTo sub (fun a b => linkerMade.contains o.name && c.made o.name a b) (c.roomFor ms) w.dot r.stop r.more && c.inputOrder false r.more &&
    r.more.all (c.within w.dot r.stop) && c.joinedIn r.addr r.stop ms)
  -- An empty section doesn't move what comes behind it. Thread-local storage without memory only moves it to its own start.
  let dot := if r.stop == r.addr then e.dot else if ms.any (·.tls) && ms.all (·.zero) then r.addr else r.stop
  let w := {w with body := none, dot, sections := made r.stop}
  if r.addr == r.stop then return w
  if ms.any (·.tls) && cmd.nobits then
    guard (x.banks.isEmpty && target.request.isNone)
    return w
  let size := r.stop-r.addr
  let banks ← Script.Load.charge target size cmd.nobits (← Script.spend e cmd r.addr r.stop)
  let loads ← Script.Load.store e.loads target size cmd.nobits
  if target.request.isSome || !x.banks.isEmpty then guard (c.loadedAt target size cmd.nobits)
  return {w with banks, loads}

/-- Run one statement. -/
def statement (x : Context) (e : Relr.Dynamic.Script.Env) (r : Room) : Step → Option Relr.Dynamic.Script.Env
  | .assign a => do
    if a.provide && (e.symbols.lookup a.name).isSome then return e
    -- The linker chooses the first page of the data so that the part to protect ends with a page. It is not the page of what comes before.
    if a.name == "." && mentions ["DATA_SEGMENT_ALIGN","DATA_SEGMENT_RELRO_END"] a.value then
      guard ((if mentions ["DATA_SEGMENT_ALIGN"] a.value then alignUp e.dot x.page else e.dot) ≤ r.addr && r.addr ≤ e.dot+2*x.page)
      return {e with dot := r.addr}
    let v ← value x e 1 a.value
    guard (a.name == "." || c.agrees a.name v.1)
    return if a.name == "." then {e with dot := v.1} else define e a.name v
  | .check t _ => do guard (← Scripted.holds x e 1 t); return e
  | .output o parts => c.output x e r o parts

/-- The section for an input section that no description takes, if the script doesn't have it. -/
def ownName (m : Member) : String := if m.name == "COMMON" then ".bss" else m.name

/-- Place a section that the script doesn't name. GNU ld can write several of one name. Expressions mean the first. -/
def aside (x : Context) (e : Relr.Dynamic.Script.Env) (r : Room) (name : String) : Option Relr.Dynamic.Script.Env :=
  (c.output x e r {name := name} []).map fun w => if (e.sections.lookup name).isSome then {w with sections := e.sections} else w

/-- Run the script. A section that it doesn't name can stand between two statements, with all input sections of that name. If the script names the section, they are
at the end of that one. -/
def course (x : Context) (left : List Member) : Relr.Dynamic.Script.Env → List Step → List Room → Option Relr.Dynamic.Script.Env
  | e, [], [] => some e
  | e, steps, r::rooms => match r.stray with
    | some name => do
      guard (x.steps.all fun | .output o _ => o.name != name | _ => true)
      guard (r.more == left.filter (ownName · == name))
      course x left (← c.aside x e r name) steps rooms
    | none => match steps with
      | [] => none
      | s::steps => do
        guard (r.more == match s with | .output o _ => left.filter (mergesInto o <| ownName ·) | _ => [])
        course x left (← c.statement x e r s) steps rooms
  | _, _::_, [] => none

/-- The size of the file's headers. -/
def headersEnd : Nat := Relr.Elf.number c.bytes 32 8 + 56*Relr.Elf.number c.bytes 56 2

/-- One nonempty output, with inherited PHDRS membership. -/
structure Occupant where
  tag : String
  name : String
  room : Room
  flags : Nat
  zero : Bool

/-- Every nonempty output must belong to exactly one declared LOAD.
An omitted tag inherits the previous one. -/
def occupants (hs : List Header) (previous : List String) : List Step → List Room → Option (List Occupant)
  | [], [] => some []
  | steps, r::rs => do
    if r.stray.isNone then
      match steps with
      | (.assign _)::ss | (.check ..)::ss => return ← occupants hs previous ss rs
      | _ => pure ()
    let (o,ms,rest) ← match r.stray, steps with
      | some name, _ => some (({name} : Scripted.Output),r.more,steps)
      | none, (step@(.output o _))::ss => some (o,step.members ++ r.more,ss)
      | _, _ => none
    let tags := if o.segments.isEmpty then previous else o.segments
    let tail ← occupants hs tags rest rs
    if r.addr == r.stop then return tail
    let [tag] := tags | none
    guard (hs.any fun h => h.name == tag && h.kind == 1)
    let cmd := request o ms
    return ⟨tag,o.name,r,4 + (if cmd.flags.testBit 0 then 2 else 0) + (if cmd.flags.testBit 2 then 1 else 0),cmd.nobits⟩ :: tail
  | _, [] => none

/-- Check the actual rows in declaration order. LOAD spans exactly its
members, plus a leading header area when requested. A zero-only tail
extends memory but not the file. -/
def declared (hs : List Header) (steps : List Step) (w : Course) : Bool :=
  (occupants hs [] steps w.rooms).any fun all =>
  (all.map (·.name)).eraseDups.length == all.length &&
  hs.length == c.view.access.length &&
    (hs.zip (c.view.access.zip c.view.physical)).all fun (h,(s,f,_),_,p) =>
      h.kind == s.kind && h.flags.all (· == f) && h.load.all (· == p) &&
      match h.kind with
      | 1 =>
        let rows := all.filter (·.tag == h.name)
        let lead := h.file || h.table
        let first := (rows.map (·.room.addr)).min?
        let endOf := fun (xs : List Occupant) => (xs.map (·.room.stop)).max?.getD (s.vaddr + if lead then c.headersEnd else 0)
        (if lead then s.offset == 0 && c.headersEnd ≤ s.filesz && first.all (s.vaddr+c.headersEnd ≤ ·)
         else first == some s.vaddr && (s.filesz == 0 || c.headersEnd ≤ s.offset)) &&
        (h.load.isSome || rows.all fun r => (w.final.sections.lookup r.name).any fun sec =>
          sec.addr == r.room.addr && p+sec.addr == s.vaddr+sec.load) &&
        s.vaddr+s.memsz == endOf rows && s.vaddr+s.filesz == endOf (rows.filter (!·.zero)) &&
        f == h.flags.getD (rows.foldl (fun g r => g ||| r.flags) 4)
      | 6 => s.offset == 64 && s.filesz+64 == c.headersEnd && f == h.flags.getD 4 &&
        c.view.physical.any fun (l,a) => l.kind == 1 && l.offset == 0 && l.vaddr+64 == s.vaddr && a+64 == p
      | 0x6474e551 => s.filesz == 0 && s.memsz == c.options.stack && s.offset == 0 && s.vaddr == 0 && p == 0 &&
        f == h.flags.getD (if c.options.execStack then 7 else 6)
      | _ => false

/-- The file is a run of the script, and no input section is lost. -/
def obeys (src : Scripted.Source) (w : Course) : Bool :=
  let (steps,left) := c.shares src
  let inputs := imports c.plan src
  let x : Context := {steps, banks := src.banks, page := c.options.pageSize, relro := c.options.relro, inputs, tlsAlign := 1}
  let start := {Script.initial false src.banks with page := x.page, headers := w.headers, later := some w.final, declared := inputs.map (·.1)}
  let values := inputs.filterMap fun (n,v) => match v with
    | .inl v => some (n,v,none)
    | .inr (i,off) => (c.home (c.program.atoms[i]!.file,(c.data i).index) off).map fun a => (n,a,none)
  -- LLD can reserve space for one more program header than it writes.
  (w.headers == c.headersEnd || c.options.lazy && w.headers == c.headersEnd+56) &&
  src.headers.all (fun hs => c.declared hs steps w) &&
  -- Invented orphan sections must not consume region or segment space.
  (Plain src ||
    w.rooms.all fun r => r.stray.isNone || (!r.more.isEmpty && r.addr == r.stop) || r.more.any fun m => m.size != 0 && (c.fixed m).isSome) &&
  left.all (fun m => m.size == 0 || (c.fixed m).isNone || w.rooms.any (·.more.contains m)) &&
  (c.course x left start steps w.rooms).any fun e => w.final == ⟨e.symbols ++ values,e.sections⟩

/-- `pages` of `Means`, but segments can share a page if it is the same one of the file. The kernel maps the later one over the other, so that one needs all rights of the first. -/
def adjoined : Bool :=
  let loads := c.view.access.filter (·.1.kind == 1)
  loads.all (fun (s,_) => s.offset % 4096 == s.vaddr % 4096 && s.vaddr+s.memsz ≤ 2^47) &&
  ((loads.zip (loads.drop 1)).all fun ((s,f,_),(t,g,_)) => alignUp (s.vaddr+s.memsz) 4096 ≤ t.vaddr/4096*4096 ||
    s.vaddr+s.memsz ≤ t.vaddr && s.vaddr+t.offset == t.vaddr+s.offset && s.filesz == s.memsz && g &&& f == f) &&
  [2,7,0x6474e552].all fun kind => (c.view.segments.filter (·.kind == kind)).length ≤ 1

/-- No record for unwinding is about the program, and the others are about the code that the table says. -/
def recordless : Bool := c.present.all (fun (i,_) => !Frames.named (c.data i)) && match c.view.unwind c.bytes with
  | none => c.view.segments.all (·.kind != 0x6474e550)
  | some (_,rows) => rows.all fun (code,at_) => c.subject at_ == some code && c.present.all fun (i,base) => code < base || base+(c.data i).size ≤ code

/-- Where output sections start that have only space, which a script asked for. The linker makes them writable. -/
def spaces : List Step → List Room → List Nat
  | s::steps, r::rooms => if r.stray.isSome then spaces (s::steps) rooms else (match s with
    | .output o ps => if r.addr < r.stop && !linkerMade.contains o.name && ps.all (· matches .members [] | .item _) then [r.addr] else []
    | _ => []) ++ spaces steps rooms
  | _, _ => []

/-- The memory in which constants can be writable. A linker starts a new segment for variables, but not if they begin on a page with something else, and not for
constants behind them. So this is a segment from its first variable on, or all of it if there is something before that variable on its page. -/
def beside (src : Scripted.Source) (w : Course) : List (Nat × Nat) :=
  let variables := (c.present.filterMap fun (i,base) => if (c.data i).writes && (c.data i).size != 0 then some base else none) ++ c.view.entries.map (·.site) ++
    (c.view.segments.filter (·.kind == 2)).map (·.vaddr) ++ (c.places.edge["_GLOBAL_OFFSET_TABLE_"]?).toList ++ (c.view.tags.lookup 3).toList ++ spaces (c.shares src).1 w.rooms
  c.view.access.flatMap fun (s,f,_) => if s.kind != 1 || f &&& 2 == 0 then [] else
    match (variables.filter fun a => s.vaddr ≤ a && a < s.vaddr+s.memsz).min? with
    | none => []
    | some v => [(if w.rooms.any fun r => r.addr < v && v-v%c.options.pageSize < r.stop then s.vaddr else v,s.vaddr+s.memsz)]

/-- The conditions of `Means` with what the script says instead of the usual rules: which names it gives to limits of the image, in which order constructors run,
whether a part of the data is protected after the start, and where the program starts if the script names no symbol. -/
def conditionsWith (src : Scripted.Source) (w : Course) : List (String × Bool) :=
  let own := src.assignments.map (·.1.name)
  let obeys := c.obeys src w
  let c : Case := {c with program := {c.program with mixed := c.beside src w}}
  let bare : Case := {c with
    places := {c.places with edge := c.places.edge.filter fun name _ => !own.contains name &&
      !(c.link.source.index[name]?).any fun k => c.place k matches .layout false}
    program := {c.program with options := {c.options with protect := false}}}
  let arrays_ := arrays.all fun (name,start,size) => match c.parts fun d => outputName d.name == "."++name, c.view.tags.lookup start, c.view.tags.lookup size with
    | some parts, some a, some n => c.fills parts a (a+n)
    | some parts, none, none => parts.isEmpty || c.view.tags.isEmpty
    | _, _, _ => false
  let entry := c.shared || ((c.link.source.index[c.options.entry.getD "_start"]?).any fun k => c.place k != .missing) ||
    (w.final.sections.lookup ".text").all fun s => s.size == 0 || c.view.start == s.addr
  -- Boolean string comparisons let the kernel evaluate the dispatch without dependent string matches.
  c.conditions.map (fun (n,v) => (n,
    if n == "names of the linker" then (bare.edges) else
    if n == "protection" then (bare.guarded) else
    if n == "section ranges" then (bare.ranges) else
    -- With a script, a program can also have nothing to load.
    if n == "program headers" then (v || c.view.access.all (·.1.kind != 1)) else
    if n == "pages" then (c.adjoined) else
    if n == "constructors" then (arrays_) else
    if n == "entry point" then (v && entry) else
    -- With --gc-sections, GNU ld can drop unwind records that the script doesn't keep.
    if n == "unwinding" then (v || c.options.gc && !(tableOf src c.link.source.files []).keeps 0 ".eh_frame" && c.recordless) else
    -- A static PIE at a fixed address still applies its relocations itself. It finds them by the dynamic table.
    if n == "startup relocations" then (v || c.options.kind == .pie && c.view.kind == 2 && (c.view.tags.lookup 7).isSome && c.places.startup.all fun (a,b) => a == b) else
    v)) ++ [("script",obeys)]

end Case

/-- INSERT, nonordinary storage and additional segment kinds need
separate rules. Segment AT is checked against the row itself. -/
def Supported (src : Scripted.Source) : Bool :=
  !src.adds && src.banks.all (fun m => m.cur == m.bank.origin) &&
  (src.banks.map (·.name)).eraseDups.length == src.banks.length &&
  src.headers.all (fun hs => (hs.map (·.name)).eraseDups.length == hs.length &&
    hs.all fun h => h.kind == 1 || ([6,0x6474e551].contains h.kind && !h.file && !h.table && h.load.isNone)) &&
  src.statements.all fun
    | .output o => o.storage == .ordinary
    | .insert .. | .moved => false
    | _ => true

/-- The file is the program, and a run of the script. As with `Means`, it can have sections of the inputs that the program does not need. -/
def Follows (p : Selection) (src : Scripted.Source) (b : ByteArray) : Prop := Supported src = true ∧ ∃ (extra : List Section) (w : Places) (f : File) (run : Course),
  p.allows extra = true ∧ File.open b w.startup = .ok f ∧ ∀ c ∈ Case.conditionsWith ⟨p.grown extra,w,f⟩ src run, c.2 = true

/-- The conditions that fail for this run at these places. -/
def failuresOf (p : Selection) (src : Scripted.Source) (w : Places) (run : Course) (b : ByteArray) (extra : List Section := []) : Result (List String) := do
  require (Supported src) "a script with statements that have no meaning here"
  let f ← File.open b w.startup
  require (p.allows extra) "sections that do not belong to the program"
  return ((Case.conditionsWith ⟨p.grown extra,w,f⟩ src run).filter (!·.2)).map (·.1)

/-- No failure means that the file is right, wherever the places and the run come from. -/
theorem follows_of_failures {p : Selection} {src : Scripted.Source} {w : Places} {run : Course} {b : ByteArray} {extra : List Section}
    (ok : failuresOf p src w run b extra = .ok []) : Follows p src b := by
  unfold failuresOf at ok
  cases plain : Supported src with
  | false => simp [plain,require,bind,Except.bind] at ok
  | true =>
    cases h : File.open b w.startup with
    | error => simp [plain,h,require,bind,Except.bind] at ok
    | ok f =>
      cases allowed : p.allows extra with
      | false => simp [plain,h,allowed,require,bind,Except.bind] at ok
      | true =>
        simp only [plain,h,allowed,require,bind,Except.bind,pure,Except.pure,ite_true,Except.ok.injEq,List.map_eq_nil_iff,List.filter_eq_nil_iff] at ok
        exact ⟨plain,extra,w,f,run,allowed,h,fun c hc => by simpa using ok c hc⟩

end SystemLink.Meaning
