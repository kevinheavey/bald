import CoreLinkLayout
import WasmLinkReach
import WasmLinkTablesTypes

/-! Give a number to everything that the module needs: an index, a table
entry or an address. The result is the `Image` that `Preserves` is about. -/
namespace WasmLink.Meaning
open CoreLink CoreLink.Layout

def pageSize : Nat := 65536
/-- The alignment of the stack, and of what follows data. -/
def stackAlign : Nat := 16

/-- A function that the module defines. -/
inductive Source where
  /-- A thing: an input function, the constructors or a wrapper. -/
  | thing (t : Thing)
  | trap (type : FuncType)
  /-- Work out the module's own addresses when it starts, if `__wasm_init_memory` does not. -/
  | start
  /-- Store addresses in data once other modules are there. -/
  | relocator
  deriving Repr, Inhabited

/-- Data segments that go together, one after another. -/
structure Group where
  name : String
  start : Nat
  stop : Nat
  /-- File, segment and address. -/
  parts : Array (Nat × Nat × Nat)
  /-- The largest alignment that a part asks for. -/
  align : Nat
  deriving Repr, Inhabited

structure Plan where
  link : Link
  settings : Settings
  image : Image := {}
  offers : List Offered := []
  /-- What the engine supplies, besides memory and the table. -/
  imports : Array Thing := #[]
  functions : Array Source := #[]
  /-- The function in each table entry from the base on. -/
  slots : Array Nat := #[]
  globals : Array Thing := #[]
  tables : Array Thing := #[]
  tags : Array Thing := #[]
  traps : Array FuncType := #[]
  trapSlots : Array FuncType := #[]
  /-- The number of the first trapping function, and the table entry of the first with an address. -/
  firstTrap : Nat := 0
  firstTrapSlot : Nat := 0
  /-- Globals that hold addresses, by value. The start function sets those that count from a base. -/
  constants : Array Address := #[]
  constantAt : Std.HashMap Address Nat := {}
  /-- After those, globals that hold addresses of thread-locals. This has the first thread's. -/
  pointers : Array Nat := #[]
  groups : Array Group := #[]
  /-- The word that lets one thread initialize shared memory. There is none if nothing needs it. -/
  flag : Option Nat := none
  hasTable : Bool := false
  /-- Whether the table has 64-bit indices. -/
  wideTable : Bool := false
  memory : Limits := ⟨0, none, false, false, none⟩
  deriving Inhabited

/-! ## Memory -/

/-- The name of the output segment for an input segment. -/
def groupName (merge : Bool) (s : Segment) : String :=
  if s.flags &&& 2 ≠ 0 then ".tdata" else if !merge then s.name else
    ([".rodata", ".data", ".bss"].find? fun p => s.name.startsWith (p ++ ".")).getD s.name

def isBss (name : String) : Bool := name == ".bss" || name.startsWith ".bss."

/-- Read-only data stays together, and zeros go last, where the file can
leave them out. -/
def groupRank (name : String) : Nat :=
  if name == ".tdata" then 0 else if name.startsWith ".rodata" then 1
  else if name.startsWith ".data" then 2 else if isBss name then 4 else 3

/-- Sort by a number, keeping the order of equals. -/
def ranked (rank : α → Nat) (l : List α) : List α := l.mergeSort fun a b => rank a ≤ rank b

/-- The live segments of each group. -/
def Link.grouped (l : Link) (merge : Bool) (live : List (Nat × Nat)) : List (String × Array (Nat × Nat)) :=
  let (names, members) := live.foldl (fun (names, members) (f, s) =>
    let name := groupName merge (l.files[f]!.segments[s]!)
    ((if members.contains name then names else name :: names), members.insert name ((members.getD name #[]).push (f, s))))
    ([], (∅ : Std.HashMap String (Array (Nat × Nat))))
  ranked (fun g => groupRank g.1) (names.reverse.map fun n => (n, members.getD n #[]))

def Link.placeGroup (l : Link) (low : Nat) (name : String) (parts : Array (Nat × Nat)) : Group :=
  let pieces := parts.toList.map fun (f, s) =>
    ((l.files[f]!.module.data[s]!).bytes.size, 2^(l.files[f]!.segments[s]!).align)
  -- Programs that walk a section start where its first segment does.
  let align := pieces.foldl (fun a p => max a p.2) 1
  let start := alignUp low align
  let spans := Layout.place start pieces
  ⟨name, start, stop start spans, (parts.toList.zip spans).toArray.map fun ((f, s), (a, _)) => (f, s, a), align⟩

/-- Where data starts, by the options. -/
def _root_.WasmLink.Settings.dataStart (s : Settings) : Result Nat := do
  let stack := s.options.stackSize
  require (stack%stackAlign == 0) "stack size must be 16-byte aligned"
  if s.stackFirst then
    let base := s.globalBase.getD (max stack stackAlign)
    require (stack ≤ base) "--global-base cannot be less than stack size when --stack-first is used"
    return base
  else return s.globalBase.getD 1024

/-- The most memory that wasm-ld lets a program ask for. -/
def Options.mostMemory (o : Options) : Nat := if o.wide then 2^34 else 2^32

/-- The limit of memory if no option gives one. Shared memory always has one, and a module that a loader places must
accept the loader's, however large that is, unless memory may not grow. As in wasm-ld, empty memory may. -/
def _root_.WasmLink.Settings.usualLimit (s : Settings) (min : Nat) : Option Nat :=
  if (!s.growableMemory ∧ min ≠ 0) ∨ (s.options.shared ∧ !s.options.movable) then some min
  else if s.options.shared then some (s.options.mostMemory/pageSize) else none

def pages (most : Nat) (what : String) (n : Nat) : Result Nat := do
  require (n%pageSize == 0) s!"{what} must be aligned to the page size ({pageSize} bytes)"
  require (n ≤ most) s!"{what} too large, cannot be greater than {most}"
  return n/pageSize

/-- The size of memory, given the end of what has a fixed place in it. -/
def _root_.WasmLink.Settings.memoryLimits (s : Settings) (used : Nat) : Result Limits := do
  let most := s.options.mostMemory
  let _ ← pages most "initial heap" s.initialHeap
  let min ← match s.initialMemory with
    | some n => do
      let p ← pages most "initial memory" n
      require (used ≤ n) s!"initial memory too small, {used} bytes needed"
      pure p
    | none => do
      let n := alignUp (used+s.initialHeap) pageSize
      require (n ≤ most) s!"memory too large, {n} bytes needed"
      pure (n/pageSize)
  let max ← match s.maxMemory with
    | some n => do
      let p ← pages most "maximum memory" n
      require (min ≤ p) s!"maximum memory too small, {min*pageSize} bytes needed"
      pure (some p)
    | none => pure (s.usualLimit min)
  return ⟨min, max, s.options.shared, s.options.wide, none⟩

/-! ## The whole plan -/

/-- The type index space that an import belongs to. -/
def Shape.space : Shape → Space
  | .func _ => .func | .table _ => .table | .memory _ => .memory | .global _ => .global | .tag _ => .tag

def number (im : Std.HashMap Thing Nat) (first : Nat) (things : Array Thing) : Std.HashMap Thing Nat :=
  things.toList.zipIdx.foldl (fun im (t, i) => im.insert t (first+i)) im

def Options.addressOf (o : Options) (t : Thing) (n : Nat) (offset : Int) : Address :=
  t.address o.movable (if o.wide then 64 else 32) n offset

/-- The address in a global of the module's own, for a claim that one exists. -/
def Image.pointed (o : Options) (im : Image) : Claim → Result Address
  | .loaded t offset => return o.addressOf t (← must (im.at t) s!"{repr t} has no number") offset
  | .pointer t offset => return ⟨.fixed, (← must (im.at t) s!"{repr t} has no number")+offset⟩
  | .fixedPointer n => .ok ⟨.fixed, n⟩
  | .threadPointer t offset => return ⟨.fixed, (← must (im.at t) s!"{repr t} has no number")+offset⟩
  | .threadOffset t offset => return ⟨.fixed, (← must (im.at t) s!"{repr t} has no number")+offset-im.threadBase⟩
  | _ => .error "not a pointer"

def Link.plan (l : Link) (s : Settings) : Result Plan := do
  let offers ← l.offers? (s.exportTable || s.options.exportAll && !s.importTable && !s.options.movable && l.files.any (·.module.imports.any (isTable ·.item)))
    ((l.features s).1.contains "mutable-globals")
  let r ← l.gather offers
  let (offers, r) := l.offerBounds offers r
  let movable := s.options.movable
  /- A loader has the only table for functions. As in wasm-ld, no table is imported for nothing. -/
  let needsTable := r.seen.contains (.made tableName) || !r.trapSlots.isEmpty || r.things.any fun
    | .slot _ => true
    | _ => false
  let s := {s with importTable := needsTable && (s.importTable || movable)}
  let rank : Std.HashMap Nat Nat := l.listed.zipIdx.foldl (fun m (f, i) => m.insert f i) {}
  /- Things of one kind in the order of the files. -/
  let sorted (index : Thing → Option (Nat × Nat)) : List Thing :=
    let rows := (r.things.toList.filterMap fun t => (index t).map (t, ·)).toArray
    (rows.toList.mergeSort fun (_, f, i) (_, g, j) =>
      let (f, g) := (rank.getD f 0, rank.getD g 0)
      f < g ∨ f = g ∧ i ≤ j).map (·.1)
  /- Imports. -/
  let outside (space : Space) := r.things.filter fun
    | .outside _ _ shape => shape.space == space
    | _ => false
  require (outside .memory).isEmpty "a symbol cannot import memory"
  let imports := #[Space.func, .table, .global, .tag].flatMap outside
  -- The host has one tag to give by each name.
  let tags := (outside .tag).toList.filterMap fun | .outside m n _ => some (m, n) | _ => none
  if let some (_, name) := tags.find? fun n => tags.count n > 1 then throw s!"tag type mismatch: {name}"
  let mut at_ := number {} 0 (outside .func)
  at_ := number at_ 0 (outside .global)
  at_ := number at_ 0 (outside .tag)
  /- Functions. -/
  let made (n : String) := r.things.filter (· == .made n)
  let wraps := l.wrapsCommands r.live r.seen.contains
  let commands := if !wraps then #[] else offers.toArray.filterMap fun o =>
    match l.exportClaim wraps o.space o.what with
    | some (.thing (.command t) _) => some (Thing.command t)
    | _ => none
  let commands := commands.foldl (fun a t => if a.contains t then a else a.push t) #[]
  /- Shared memory has to be initialized by code. -/
  let boots := s.options.shared && r.things.any fun
    | .data f i _ => (l.segment? f i).any fun (_, b, _) => !b.isEmpty
    | _ => false
  for name in s.options.exports do
    require (boots || !startNames.contains name || l.chosen.contains name) s!"symbol exported via --export not found: {name}"
  let offers := if boots then offers else offers.filter fun o => !startNames.any fun n => o.what == .thing (.made n) 0
  let own := made "__wasm_call_ctors" ++ made threadName ++ if boots then #[.made "__wasm_init_memory"] else #[]
  let inputs := (sorted fun | .func f i => some (f, i) | _ => none).toArray
  let first := (outside .func).size
  let firstTrap := first+own.size
  at_ := number at_ first own
  at_ := number at_ (firstTrap+r.traps.size) inputs
  at_ := number at_ (firstTrap+r.traps.size+inputs.size) commands
  let functions := own.map .thing ++ r.traps.map .trap ++ inputs.map .thing ++ commands.map .thing
  /- Tables. The one for functions comes first, for code that takes that for granted. -/
  let slots := r.things.filter fun | .slot _ => true | _ => false
  let hasTable := needsTable || s.importTable
  let tables := (sorted fun | .table f i => some (f, i) | _ => none).toArray
  let given := if s.importTable then 1 else 0
  let table := if s.importTable then 0 else (outside .table).size
  at_ := number at_ given (outside .table)
  at_ := number at_ ((outside .table).size+hasTable.toNat) tables
  at_ := number at_ table (made tableName)
  at_ := number at_ s.tableBase slots
  let firstTrapSlot := s.tableBase+slots.size
  let entries ← slots.mapM fun
    | .slot t => must at_[t]? s!"{repr t} has no number"
    | _ => throw "not a table entry"
  let entries := entries ++ r.trapSlots.map fun t => firstTrap+(r.traps.idxOf? t).getD 0
  let tags := (sorted fun | .tag f i => some (f, i) | _ => none).toArray
  at_ := number at_ (outside .tag).size tags
  /- Data. -/
  let live := (r.things.foldl (fun (seen, out) t => match t with
    | .data f s _ => if seen.contains (f, s) then (seen, out) else (seen.insert (f, s), out.push (Thing.data f s 0))
    | _ => (seen, out)) ((∅ : Std.HashSet (Nat × Nat)), #[])).2
  let live := (live.toList.map fun | .data f s _ => (f, s) | _ => (0, 0)).mergeSort fun (f, i) (g, j) =>
    let (f, g) := (rank.getD f 0, rank.getD g 0)
    f < g ∨ f = g ∧ i ≤ j
  let start ← if movable then pure 0 else s.dataStart
  let mut low := start
  let mut groups := #[]
  let mut segments : Std.HashMap (Nat × Nat) Nat := {}
  let mut threads : Image := {}
  for (name, parts) in l.grouped s.mergeSegments live do
    let g := l.placeGroup low name parts
    low := g.stop
    groups := groups.push g
    if name == ".tdata" then
      threads := {threadBase := g.start, threadSize := g.stop-g.start, threadAlign := g.align}
    for (f, i, a) in g.parts do segments := segments.insert (f, i) a
  let flag := if boots then some (alignUp low 4) else none
  let dataEnd := (flag.map (·+4)).getD low
  if let some a := flag then at_ := at_.insert (.made flagName) a
  for t in r.things do if let .data f i p := t then
    at_ := at_.insert t ((segments.getD (f, i) 0)+p)
  let after := alignUp dataEnd stackAlign
  let top := if movable then 0 else if s.stackFirst then s.options.stackSize else after+s.options.stackSize
  let heap := if movable then dataEnd else if s.stackFirst then after else top
  let memory ← s.memoryLimits heap
  /- Symbols of the linker's own that are addresses. -/
  for t in r.things do if let .made name := t then
    let address := match name with
      | "__heap_base" => some heap
      | "__heap_end" => some (memory.min*pageSize%2^(if s.options.wide then 64 else 32))
      | "__data_end" => some dataEnd
      | "__global_base" | "__dso_handle" => some start
      | "__stack_low" => some (top-s.options.stackSize)
      | "__stack_high" => some top
      | "__wasm_first_page_end" => some pageSize
      | "__rodata_start" => some (((groups.find? fun g => groupRank g.name == 1).map (·.start)).getD start)
      | "__rodata_end" => some (((groups.toList.reverse.find? fun g => groupRank g.name == 1).map (·.stop)).getD start)
      | _ => (bounds? name).map fun x => match groups.find? (·.name == x) with
        | some g => if name.startsWith "__start_" then g.start else g.stop
        | none => dataEnd
    if let some a := address then at_ := at_.insert t a
  /- Globals. -/
  let globals := (r.things.filter fun | .made n => madeGlobals.contains n | _ => false) ++
    (sorted fun | .global f i => some (f, i) | _ => none).toArray
  at_ := number at_ (outside .global).size globals
  let image : Image := {threads with
    place := at_, live := r.live, table := if hasTable then table else 0, tableBase := s.tableBase
    stackTop := if movable then none else some top }
  let mut constants := #[]
  let mut constantAt : Std.HashMap Address Nat := {}
  let exported := offers.filterMap fun o => l.exportClaim wraps o.space o.what
  let there : Claim → Bool
    | .loaded (.made n) _ | .pointer (.made n) _ => boots || !startNames.contains n
    | _ => true
  for c in r.pointers.toList.filter there ++ exported.filter fun | .pointer .. | .fixedPointer _ | .threadOffset .. => true | _ => false do
    let a ← image.pointed l.options c
    if !constantAt.contains a then
      constantAt := constantAt.insert a ((outside .global).size+globals.size+constants.size)
      constants := constants.push a
  let mut pointers := #[]
  for c in r.threadPointers do
    let a := (← image.pointed l.options c).offset
    if !pointers.contains a then pointers := pointers.push a
  let base := movable && !s.options.shared && r.seen.contains (.made "__tls_base")
  require (!r.threadStores || r.seen.contains (.made threadName))
    "a thread-local holds an address that only __wasm_init_tls can store, and nothing uses that: --export it"
  let functions := functions ++ (if !boots && constants.any (·.base != .fixed) || base then #[.start] else #[]) ++
    if r.stores then #[.relocator] else #[]
  let wideTable := l.wideTable r.things
  require (!movable || wideTable == s.options.wide) "code for a 32-bit table in a module that a loader is to place"
  return {
    link := l, settings := s, image, offers, imports, functions, slots := entries, globals, tables, tags
    traps := r.traps, trapSlots := r.trapSlots, firstTrap, firstTrapSlot, constants, constantAt, pointers, groups, flag
    hasTable, memory, wideTable }

end WasmLink.Meaning
