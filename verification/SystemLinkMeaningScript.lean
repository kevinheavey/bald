import SystemLinkMeaning
import SystemLinkSegments

/-! What a linker script asks for, besides what `Means` says about every link. The file has to be a run of the script: we go through the statements from
the top with a location counter, as the manual of GNU ld describes it. `Room` has what the linker chose on the way, since a script leaves some things open: how
large the linker's own tables and joined constants are, and where a section goes that the script doesn't name. An expression can read a name, an address or a
size that comes later. It then gets the one of the finished file.

Left out are MEMORY, PHDRS, load addresses (AT) and fill patterns (`Plain`). -/
namespace SystemLink.Meaning
open Relr.Dynamic Scripted
open Relr.Dynamic.Script (Tree Later)

/-- What the linker chose at a statement, or for sections between two statements that the script doesn't name. -/
structure Room where
  /-- The name of a section that the script doesn't name. -/
  stray : Option String := none
  addr : Nat := 0
  align : Nat := 1
  /-- Where the location counter is behind each description of input sections. -/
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

/-- The order of these sections is that of the inputs, as far as the command decides it. If they are sorted, that counts for sections of one name. Sections
that describe others (SHF_LINK_ORDER) follow the order of these. -/
def inputOrder (sorted : Bool) (ms : List Member) : Bool :=
  let atoms := ms.filterMap fun m => match m.piece, c.fixed m with | .atom i, some a => some (i,a) | _, _ => none
  let described := fun (i : Nat) => if (c.data i).flags &&& 0x80 == 0 then none else c.places.base[(c.program.atoms[i]!.file,(c.data i).link)]?
  inTurn (fun j i => match described j, described i with
    | some a, some b => a < b
    | _, _ => (!sorted || (c.data i).name == (c.data j).name) && c.ordered j i) atoms

/-- One section behind another: at the next address that suits it. Behind something that the linker writes itself, it can be further away. -/
def packed (sub : Option Nat) (w : Nat × Bool) (m : Member) : Option (Nat × Bool) := match c.fixed m with
  | none => some (w.1,w.2 || m.size != 0)
  | some a =>
    let next := alignUp w.1 (sub.getD m.align)
    if a == next || w.2 && next ≤ a && a % sub.getD m.align == 0 then some (a+m.size,w.2) else none

/-- Sections in a row, from `dot` to `stop`. With `open_`, there can be more than the inputs have. -/
def rowed (sub : Option Nat) (open_ : Bool) (dot stop : Nat) (ms : List Member) : Bool :=
  (ms.foldlM (c.packed sub) (dot,open_)).any fun (last,more) => last == stop || more && last ≤ stop

/-- What only the linker writes. A description can name it. -/
def written : List String := reserved ++ [".plt.got",".iplt",".igot",".igot.plt",".rela.iplt",".rela.got",".rela.data",".rela.text",".rela.bss",".rela.init",".rela.ifunc",
  ".note.gnu.build-id",".note.gnu.property",".eh_frame",".data.rel.ro"]

/-- A name that the program or the loader reads has the value of the script. -/
def named (name : String) (v : Nat) : Bool := (c.places.edge[name]?).all (· == v)

/-- The linker's own contents can be in this place. -/
def opened : Item → Bool
  | .select s => written.any fun n => s.patterns.any (Script.Pattern.test n)
  | _ => false

/-- Run one statement inside of an output section. -/
def inside (x : Context) (sub : Option Nat) (e : Relr.Dynamic.Script.Env) (dots : List Nat) : Item × Scripted.Part → Option (Relr.Dynamic.Script.Env × List Nat)
  | (_,.item (.assign a)) => do
    if a.provide && (e.symbols.lookup a.name).isSome then return (e,dots)
    let v ← value x e 1 a.value
    guard (if a.name == "." then e.dot ≤ v.1 else c.named a.name v.1)
    return (if a.name == "." then {e with dot := v.1} else define e a.name v,dots)
  | (_,.item (.check t _)) => do guard (← Scripted.holds x e 1 t); return (e,dots)
  | (_,.item (.bytes n t)) => do
    let v ← value x e.forData 1 t
    guard ((c.number e.dot n).all (· == v.1 % 2^(8*n)))
    return ({e with dot := e.dot+n},dots)
  | (s,.members ms) => do
    guard (c.rowed sub (opened s) e.dot (← dots.head?) ms && c.inputOrder (s matches .select {keys := _::_, ..}) ms)
    return ({e with dot := dots.headD 0},dots.drop 1)
  | _ => some (e,dots)

/-- Run the statement for an output section. It starts at the next address with the alignment that its contents ask for. What the linker writes
itself can ask for more, and so can thread-local storage, which starts with the largest alignment of all of it. -/
def output (x : Context) (e : Relr.Dynamic.Script.Env) (r : Room) (o : Scripted.Output) (parts : List Scripted.Part) : Option Relr.Dynamic.Script.Env := do
  let number := fun (t : Option Tree) => match t with | none => some none | some t => (value x e 1 t).map fun v => some v.1
  let sub ← number o.subalign
  let ms := (parts.flatMap fun | .members ms => ms | _ => []) ++ r.more
  let least := (ms.filter fun m => (c.fixed m).isSome).foldl (fun n m => max n (sub.getD m.align)) ((← number o.align).getD 1)
  let more := written.contains o.name || o.items.any opened || ms.any fun m => m.tls || (c.fixed m).isNone
  guard (r.align == least || more && least < r.align && r.align ≤ 4096 && 2^r.align.log2 == r.align)
  guard (r.addr == alignUp ((← number o.address).getD e.dot) r.align)
  let made := fun (stop : Nat) => (o.name,(⟨r.addr,r.addr,stop-r.addr,r.align⟩ : Relr.Dynamic.Script.Section))::e.sections
  let (w,_) ← ((o.items.zip parts).foldlM (init := ({e with dot := r.addr, body := some o.name, sections := made r.addr},r.dots)) fun (w,d) p => c.inside x sub w d p)
  guard (c.rowed sub (written.contains o.name) w.dot r.stop r.more && c.inputOrder false r.more)
  -- An empty section doesn't move what comes behind it, and neither does thread-local storage that has no memory.
  let dot := if r.stop == r.addr || ms.any (·.tls) && ms.all (·.zero) then e.dot else r.stop
  return {w with body := none, dot, sections := made r.stop}

/-- Run one statement. -/
def statement (x : Context) (e : Relr.Dynamic.Script.Env) (r : Room) : Step → Option Relr.Dynamic.Script.Env
  | .assign a => do
    if a.provide && (e.symbols.lookup a.name).isSome then return e
    -- The linker chooses the first page of the data so that the part to protect ends with a page.
    if a.name == "." && mentions ["DATA_SEGMENT_ALIGN","DATA_SEGMENT_RELRO_END"] a.value then
      guard (e.dot ≤ r.addr && r.addr ≤ e.dot+2*x.page)
      return {e with dot := r.addr}
    let v ← value x e 1 a.value
    guard (a.name == "." || c.named a.name v.1)
    return if a.name == "." then {e with dot := v.1} else define e a.name v
  | .check t _ => do guard (← Scripted.holds x e 1 t); return e
  | .output o parts => c.output x e r o parts

/-- Run the script. A section that it doesn't name can stand between two statements, with all input sections of that name. -/
def course (x : Context) (left : List Member) : Relr.Dynamic.Script.Env → List Step → List Room → Option Relr.Dynamic.Script.Env
  | e, [], [] => some e
  | e, steps, r::rooms => match r.stray with
    | some name => do
      guard (r.more == left.filter fun m => (if m.name == "COMMON" then ".bss" else m.name) == name)
      course x left (← c.output x e r {name := name} []) steps rooms
    | none => match steps with
      | [] => none
      | s::steps => do course x left (← c.statement x e r s) steps rooms
  | _, _::_, [] => none

/-- The file is a run of the script, and no input section is lost. -/
def obeys (src : Scripted.Source) (w : Course) : Bool :=
  let (steps,left) := c.shares src
  let inputs := imports c.plan src
  let x : Context := {steps, banks := [], page := c.options.pageSize, relro := c.options.relro, inputs, tlsAlign := 1}
  let start := {Script.initial false [] with page := x.page, headers := w.headers, later := some w.final, declared := inputs.map (·.1)}
  let values := inputs.filterMap fun (n,v) => match v with
    | .inl v => some (n,v,none)
    | .inr (i,off) => (c.home (c.program.atoms[i]!.file,(c.data i).index) off).map fun a => (n,a,none)
  w.headers == Relr.Elf.number c.bytes 32 8 + 56*Relr.Elf.number c.bytes 56 2 &&
  left.all (fun m => m.size == 0 || (c.fixed m).isNone || w.rooms.any (·.more.contains m)) &&
  (c.course x left start steps w.rooms).any fun e => w.final == ⟨e.symbols ++ values,e.sections⟩

/-- The conditions of `Means` with what the script says instead of the usual rules: which names it gives to limits of the image, in which order constructors run,
whether a part of the data is protected after the start, and where the program starts if the script names no symbol. -/
def conditionsWith (src : Scripted.Source) (w : Course) : List (String × Bool) :=
  let own := src.assignments.map (·.1.name)
  let bare : Case := {c with
    places := {c.places with edge := c.places.edge.filter fun name _ => !own.contains name}
    program := {c.program with options := {c.options with protect := false}}}
  -- If the script puts constants beside variables, the program can write them.
  let beside := c.program.atoms.map fun a =>
    if (c.places.base[(a.file,a.data.index)]?).any (c.writable · a.data.size) then {a with data := {a.data with flags := a.data.flags ||| 1}} else a
  -- Unwind records and exception tables that the program can write are left out here.
  let mixed := c.program.atoms.any fun a => (Frames.named a.data || a.data.name.startsWith ".gcc_except_table") &&
    ((c.view.segments.find? (·.kind == 0x6474e550)).any fun s => c.writable s.vaddr s.memsz || (c.places.base[(a.file,a.data.index)]?).any (c.writable · 1))
  let arrays_ := arrays.all fun (name,start,size) => match c.parts fun d => outputName d.name == "."++name, c.view.tags.lookup start, c.view.tags.lookup size with
    | some parts, some a, some n => c.fills parts a (a+n)
    | some parts, none, none => parts.isEmpty || c.view.tags.isEmpty
    | _, _, _ => false
  let entry := c.shared || ((c.link.source.index[c.options.entry.getD "_start"]?).any fun k => c.place k != .missing) ||
    (w.final.sections.lookup ".text").all fun s => s.size == 0 || c.view.start == s.addr
  c.conditions.map (fun (n,v) => (n,match n with
    | "names of the linker" => bare.edges
    | "sections" => {c with program := {c.program with atoms := beside}}.sections
    | "protection" => bare.guarded
    | "section ranges" => bare.ranges
    | "constructors" => arrays_
    | "entry point" => v && entry
    -- With --gc-sections, GNU ld only leaves unwind records in the file that the script keeps.
    | "unwinding" => v || c.options.gc && !(tableOf src c.link.source.files []).keeps 0 ".eh_frame" || mixed
    -- A static PIE at a fixed address still applies its relocations itself.
    | "startup relocations" => v || c.options.kind == .pie && c.view.kind == 2
    | _ => v)) ++ [("script",c.obeys src w)]

end Case

/-- These parts of a script have no meaning here yet. -/
def Plain (src : Scripted.Source) : Bool := src.banks.isEmpty && src.headers.isNone && src.statements.all fun
  | .output o => o.load.isNone && o.bank.isNone && o.loadBank.isNone && o.storage == .ordinary
  | _ => true

/-- The file is the program, and a run of the script. As with `Means`, it can have sections of the inputs that the program does not need. -/
def Follows (p : Selection) (src : Scripted.Source) (b : ByteArray) : Prop := ∃ (extra : List Section) (w : Places) (f : File) (run : Course),
  p.allows extra = true ∧ File.open b w.startup = .ok f ∧ ∀ c ∈ Case.conditionsWith ⟨p.grown extra,w,f⟩ src run, c.2 = true

/-- The conditions that fail for this run at these places. -/
def failuresOf (p : Selection) (src : Scripted.Source) (w : Places) (run : Course) (b : ByteArray) (extra : List Section := []) : Result (List String) := do
  let f ← File.open b w.startup
  require (p.allows extra) "sections that do not belong to the program"
  return ((Case.conditionsWith ⟨p.grown extra,w,f⟩ src run).filter (!·.2)).map (·.1)

/-- No failure means that the file is right, wherever the places and the run come from. -/
theorem follows_of_failures {p : Selection} {src : Scripted.Source} {w : Places} {run : Course} {b : ByteArray} {extra : List Section}
    (ok : failuresOf p src w run b extra = .ok []) : Follows p src b := by
  unfold failuresOf at ok
  cases h : File.open b w.startup with
  | error => rw [h] at ok; cases ok
  | ok f =>
    rw [h] at ok
    cases allowed : p.allows extra with
    | false => simp [allowed,require,bind,Except.bind] at ok
    | true =>
      simp only [allowed,require,bind,Except.bind,pure,Except.pure,ite_true,Except.ok.injEq,List.map_eq_nil_iff,List.filter_eq_nil_iff] at ok
      exact ⟨extra,w,f,run,allowed,h,fun c hc => by simpa using ok c hc⟩

end SystemLink.Meaning
