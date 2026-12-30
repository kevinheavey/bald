import Std.Data.HashMap
import CoreLinkWalk
import WasmLinkMeaningModule

/-! Which files enter a link and which definition each name gets, as
wasm-ld decides. Inputs are read in order. A strong reference to a name
that an archive member defines loads the member at once, before the rest of
the file that needs it. `Chosen` states what the result means for the files
that were loaded. -/
namespace WasmLink.Meaning
open CoreLink

/-- WASM_SYM_* bits. -/
def Symbol.weak (s : Symbol) : Bool := s.flags &&& 3 = 1
def Symbol.isLocal (s : Symbol) : Bool := s.flags &&& 3 = 2
def Symbol.hidden (s : Symbol) : Bool := s.flags &&& 4 ≠ 0
def Symbol.exported (s : Symbol) : Bool := s.flags &&& 0x20 ≠ 0
def Symbol.noStrip (s : Symbol) : Bool := s.flags &&& 0x80 ≠ 0
def Symbol.threadLocal (s : Symbol) : Bool := s.flags &&& 0x100 ≠ 0
def Symbol.explicit (s : Symbol) : Bool := s.flags &&& 0x40 ≠ 0

/-- What a link makes. -/
inductive Output where
  /-- A program at a fixed address. -/
  | program
  /-- A program that a loader places. -/
  | pie
  /-- A library that a loader places. Other modules can replace what it defines. -/
  | library
  deriving DecidableEq, Repr, Inhabited

structure Options where
  output : Output := .program
  /-- Leave names that nothing defines to a loader, as `--unresolved-symbols=import-dynamic` asks. -/
  dynamic : Bool := false
  /-- -Bsymbolic: a library uses its own definitions. -/
  symbolic : Bool := false
  /-- Exported and required to exist, unless there is no entry. -/
  entry : Option String := some "_start"
  /-- -u -/
  undefined : List String := []
  /-- --export and --export-if-defined -/
  exports : List String := []
  exportsIfDefined : List String := []
  exportDynamic : Bool := false
  exportAll : Bool := false
  allowUndefined : Bool := false
  /-- Pass over names to export that nothing defines. -/
  ignoreExports : Bool := false
  /-- --wrap -/
  wraps : List String := []
  gc : Bool := true
  stackSize : Nat := 65536
  /-- 64-bit addresses. -/
  wide : Bool := false
  /-- What stub libraries say the host supplies, and the exports that each name needs
  in return. -/
  stubs : Std.HashMap String (List String) := {}
  /-- --shared-memory -/
  shared : Bool := false
  /-- The names that memory is exported by. -/
  memoryNames : List String := ["memory"]
  /-- Keep the first of several strong definitions. No command asks for that here. It is for
  statements about files that contradict each other. -/
  multiple : Bool := false
  deriving Repr, Inhabited

/-- Whether a loader chooses where data and table entries go. -/
def Options.movable (o : Options) : Bool := o.output != .program

/-- The name that a reference to `name` means, which `--wrap` changes. -/
def Options.means (o : Options) (name : String) : String :=
  if o.wraps.contains name then "__wrap_" ++ name
  else match o.wraps.find? fun w => name == "__real_" ++ w with
    | some w => w
    | none => name

/-- What a shared library exports by a name. -/
inductive Supplied where
  | func (type : FuncType)
  | data
  deriving DecidableEq, Repr, Inhabited

/-- What a shared library supplies. An immutable global holds an address, counted from the
start of the library's data. -/
def supplies (m : Module) : List (String × Supplied) :=
  m.exports.toList.filterMap fun e => match e.space with
    | .func => ((defined? m isFunc m.functions e.index).bind fun f =>
        typeAt m f.type).map (e.name, .func ·)
    | .global => match defined? m isGlobal m.globals e.index with
      | some g => if g.type.mutable then none else some (e.name, .data)
      | none => none
    | _ => none

def Supplied.kind : Supplied → SymbolKind
  | .func _ => .func
  | .data => .data

/-- A symbol of a loaded file. -/
abbrev Row := Nat × Nat

structure Link where
  options : Options
  /-- Loaded files, in the order that reading them began. -/
  files : Array ObjectFile
  /-- The same files in the order that reading them ended, which is the
  order of their contents and constructors. -/
  listed : List Nat
  /-- Files that are in the link whether or not anything needs them. The others
  were found in archives. -/
  direct : List Nat
  /-- The first file with each COMDAT group. The others drop their copies. -/
  groups : Std.HashMap String Nat
  chosen : Std.HashMap String Row
  /-- The first reference to each name that is not weak. If nothing defines the
  name, weak references to it get what this one imports. -/
  wanted : Std.HashMap String Row := {}
  /-- What shared libraries supply, unless a file's definition comes before them or is strong. -/
  supplied : Std.HashMap String Supplied := {}
  /-- The file names of those libraries. -/
  needed : List String := []
  /-- For each name that some file leaves undefined and calls, the first such symbol. Its type counts for all of them. A file that only
  takes a function's address need not know its type. -/
  callers : Std.HashMap String Row := {}
  deriving Inhabited

/-- A complaint about the first file whose memory has another width than the options say. -/
def Link.wrongWidth (l : Link) : Option String :=
  (l.files.find? fun o => (o.module.memories.toList ++ o.module.imports.toList.filterMap fun i =>
      match i.item with | .memory m => some m | _ => none).any (·.wide != l.options.wide)).map fun o =>
    if l.options.wide then s!"{o.path}: wasm32 object file can't be linked in wasm64 mode"
    else s!"{o.path}: must specify -mwasm64 to process wasm64 object files"

def Link.symbol? (l : Link) (r : Row) : Option Symbol := l.files[r.1]?.bind (·.symbols[r.2]?)

/-- Whether file `f` keeps a part, being the first with each group that holds it. -/
def Link.keeps (l : Link) (f : Nat) (p : Part) : Bool :=
  match l.files[f]? with
  | some o => o.comdats.all fun c => !c.parts.contains p || l.groups[c.name]? == some f
  | none => false

def Definition.part? (k : SymbolKind) : Definition → Option Part
  | .index n => if k = .func then some (.func n) else none
  | .data s _ _ => some (.data s)
  | .custom n => some (.custom n)
  | _ => none

/-- Whether a row defines its symbol in this link. -/
def Link.defines (l : Link) (r : Row) : Bool :=
  match l.symbol? r with
  | some s => s.definition != .undefined && (Definition.part? s.kind s.definition).all (l.keeps r.1)
  | none => false

/-- Whether a row defines `name` for other files. -/
def Link.offers (l : Link) (name : String) (r : Row) : Bool :=
  l.defines r && (l.symbol? r).any fun s => s.name == name && !Symbol.isLocal s && s.kind != .section_

/-- What it means to have chosen one definition of each name. A strong
definition is the only strong one. A weak one is chosen only if there is no
strong one. `resolve` takes the first that it reads. A shared library can take the
place of a weak one. -/
structure Chosen (l : Link) : Prop where
  offered : ∀ name r, l.chosen[name]? = some r → l.offers name r = true
  best : ∀ name r s, l.offers name r = true → l.symbol? r = some s →
    (∃ c d, l.chosen[name]? = some c ∧ l.symbol? c = some d ∧ d.kind = s.kind ∧
      (Symbol.weak s = false → c = r)) ∨
    Symbol.weak s = true ∧ (l.supplied[name]?).isSome = true

def Link.rows (l : Link) : List Row :=
  (List.range l.files.size).flatMap fun f =>
    (List.range ((l.files[f]?.map (·.symbols.size)).getD 0)).map fun s => (f, s)

def bestOk (l : Link) (name : String) (r : Row) (s : Symbol) : Bool :=
  match l.chosen[name]? with
  | none => Symbol.weak s && (l.supplied[name]?).isSome
  | some c => match l.symbol? c with
    | none => false
    | some d => d.kind = s.kind ∧ (Symbol.weak s = false → c = r)

def Link.chosenOk (l : Link) : Bool :=
  (l.chosen.toList.all fun (name, r) => l.offers name r) &&
  l.rows.all fun r => (l.symbol? r).all fun s => !l.offers s.name r || bestOk l s.name r s

theorem Link.mem_rows {l : Link} {r : Row} {s} (h : l.symbol? r = some s) : r ∈ l.rows := by
  obtain ⟨f, i⟩ := r
  simp only [Link.symbol?, Option.bind_eq_some_iff] at h
  obtain ⟨o, ho, hs⟩ := h
  have hf : f < l.files.size := (Array.getElem?_eq_some_iff.mp ho).1
  have hi : i < o.symbols.size := (Array.getElem?_eq_some_iff.mp hs).1
  simp only [Link.rows, List.mem_flatMap, List.mem_range, List.mem_map]
  exact ⟨f, hf, i, by simpa [ho] using hi, rfl⟩

theorem Link.chosen_sound {l : Link} (h : l.chosenOk = true) : Chosen l := by
  simp only [Link.chosenOk, Bool.and_eq_true, List.all_eq_true] at h
  constructor
  · intro name r hr
    exact h.1 (name, r) (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hr)
  · intro name r s ho hs
    have hn : s.name = name := by
      simp only [Link.offers, Bool.and_eq_true, hs, Option.any_some, beq_iff_eq] at ho
      exact ho.2.1.1
    have := h.2 r (Link.mem_rows hs)
    simp only [hs, Option.all_some, hn, ho, Bool.not_true, Bool.false_or] at this
    unfold bestOk at this
    split at this
    · exact .inr (by simpa using this)
    rename_i c hc
    split at this
    · cases this
    rename_i d hd
    simp only [decide_eq_true_eq] at this
    exact .inl ⟨c, d, hc, hd, this⟩

/-- What reading the inputs has found out about a name. -/
structure Known where
  /-- Whether something other than a weak reference needs it. -/
  needed : Bool := false
  /-- The first archive member that defines it. -/
  member : Option Nat := none
  /-- The member had been loaded when it offered the name, or was loaded for it at once. wasm-ld doesn't ask it again then, so if the
  member had to drop its definition with a COMDAT group, a later member can supply the name. -/
  late : Bool := false
  row : Option Row := none
  /-- What a shared library supplies, if no row takes its place. -/
  supplied : Option Supplied := none
  deriving Inhabited

def Known.found (k : Known) : Bool := k.row.isSome || k.supplied.isSome

structure Loading where
  files : Array ObjectFile := #[]
  listed : Array Nat := #[]
  direct : List Nat := []
  groups : Std.HashMap String Nat := {}
  names : Std.HashMap String Known := {}
  wanted : Std.HashMap String Row := {}
  /-- Files that are being read, innermost first. -/
  reading : List Nat := []
  /-- `Options.multiple` -/
  multiple : Bool := false
  /-- The last archive member that was loaded while it offered its names. -/
  stopped : Option Nat := none
  deriving Inhabited

/-- A piece of work. One reference can load a member in the middle of a file,
so each symbol is a piece. -/
inductive Task where
  /-- `direct` files are in the link whether or not anything needs them. -/
  | start (file : ObjectFile) (direct : Bool)
  /-- A symbol of the file that is being read. -/
  | symbol (index : Nat)
  | finish
  /-- An archive member defines a name. -/
  | offer (name : String) (member : Nat)
  /-- A shared library exports a name. -/
  | supply (name : String) (what : Supplied)
  | need (name : String)
  /-- `--wrap`, if anything mentioned the name. -/
  | wrap (name : String)

/-- Read a file. -/
def read (o : ObjectFile) (direct : Bool) : List Task :=
  .start o direct :: (List.range o.symbols.size).map .symbol ++ [.finish]

namespace Loading

/-- A strong reference, from a file or an option. -/
def need (s : Loading) (name : String) : Loading × List Nat :=
  let known := s.names.getD name {}
  ({s with names := s.names.insert name {known with needed := true}},
    if known.found then [] else known.member.toList)

def start (s : Loading) (o : ObjectFile) (direct : Bool) : Loading :=
  let f := s.files.size
  {s with
    files := s.files.push o
    groups := o.comdats.foldl (fun g c => g.insertIfNew c.name f) s.groups
    direct := if direct then f :: s.direct else s.direct
    reading := f :: s.reading}

def symbol (s : Loading) (i : Nat) : Result (Loading × List Nat) := do
  let f::_ := s.reading | throw "a symbol outside of a file"
  let l : Link := {options := {}, files := s.files, listed := [], direct := [], groups := s.groups, chosen := {}}
  let some sym := l.symbol? (f, i) | throw "missing symbol"
  if Symbol.isLocal sym ∨ sym.kind = .section_ then return (s, [])
  if l.defines (f, i) then
    let known := s.names.getD sym.name {}
    let replace ← match known.row with
      | none => match known.supplied with
        | none => pure true
        | some old =>
          require (old.kind = sym.kind) s!"{sym.name} has two kinds of definition"
          pure (!Symbol.weak sym)
      | some r =>
        let some old := l.symbol? r | throw "missing symbol"
        if old.kind ≠ sym.kind then throw s!"{sym.name} has two kinds of definition"
        if Symbol.weak sym then pure false
        else if Symbol.weak old then pure true
        else if s.multiple then pure false
        else throw s!"duplicate symbol {sym.name} in {s.files[r.1]!.path} and {s.files[f]!.path}"
    return (if replace then {s with names := s.names.insert sym.name {known with row := some (f, i), supplied := none}} else s, [])
  else if Symbol.weak sym then return (s, [])
  else return {s with wanted := s.wanted.insertIfNew sym.name (f, i)}.need sym.name

def offer (s : Loading) (name : String) (member : Nat) : Loading × List Nat :=
  let known := s.names.getD name {}
  if known.found ∨ known.member.isSome ∧ known.late = false then (s, [])
  else
    let late := known.needed || s.stopped == some member
    ({s with names := s.names.insert name {known with member := some member, late}, stopped := if known.needed then some member else s.stopped},
      if known.needed then [member] else [])

/-- The first library to supply a name counts, and archives are not searched for it then. -/
def supply (s : Loading) (name : String) (what : Supplied) : Loading :=
  let known := s.names.getD name {}
  if known.found then s else {s with names := s.names.insert name {known with supplied := some what}}

def step (s : Loading) : Task → Result (Loading × List Nat)
  | .start o direct => .ok (s.start o direct, [])
  | .symbol i => s.symbol i
  | .finish => match s.reading with
    | [] => .error "no file is being read"
    | f::outer => .ok ({s with listed := s.listed.push f, reading := outer}, [])
  | .offer name member => .ok (s.offer name member)
  | .supply name what => .ok (s.supply name what, [])
  | .need name => .ok (s.need name)
  | .wrap w => .ok (if s.names.contains w then s.need ("__wrap_" ++ w) else (s, []))

def walk : Walk Loading Task := ⟨step, true⟩

/-- Whether a file has a symbol of this name. -/
def mentions (s : Loading) (name : String) : Bool := s.files.any fun o => o.symbols.any fun x => x.name == name && !Symbol.isLocal x

end Loading

/-- Put archive members into the pool. Gives the work of reading the input. -/
def shelve (pool : Pool Task) : Input → Result (Pool Task × List Task)
  | .object o => .ok (pool, read o true)
  | .archive _ members whole =>
    if whole then .ok (pool, members.toList.flatMap (read · true)) else
    .ok (pool ++ members.map fun o => some (read o false),
      (members.toList.mapIdx fun k o => (o.symbols.toList.filter fun sym =>
        !Symbol.isLocal sym && sym.definition != .undefined && sym.kind != .section_).map
          fun sym => .offer sym.name (pool.size + k)).flatten)
  | .shared _ module _ => .ok (pool, (supplies module).map fun (name, what) => .supply name what)

/-- Load the exports that a used stub needs, and return them too. A weak reference is a
use, though it does not import the stub. Each round but the last uses another stub. -/
def loadStubs (stubs : Std.HashMap String (List String)) : Nat → Std.HashSet String → Loading → Pool Task →
    Result (List String × Loading)
  | 0, _, s, _ => .ok ([], s)
  | fuel+1, done, s, pool => do
    let mut used : List String := []
    for o in s.files do
      for sym in o.symbols do
        if sym.definition ≠ .undefined ∨ Symbol.isLocal sym then continue
        if (s.names.getD sym.name {}).found then continue
        let outer := (sym.import_.bind (o.module.imports[·]?)).map (·.name)
        for name in sym.name :: outer.toList do
          if stubs.contains name ∧ !done.contains name ∧ !used.contains name then used := name :: used
    if used.isEmpty then return ([], s)
    let exports := used.flatMap fun name => stubs.getD name []
    let (s, pool) ← Loading.walk.run s pool (exports.map .need)
    let (more, s) ← loadStubs stubs fuel (done.insertMany used) s pool
    return (exports ++ more, s)

/-- `Link.callers` of these files. -/
def callersOf (options : Options) (files : Array ObjectFile) : Std.HashMap String Row :=
  (List.range files.size).foldl (init := {}) fun known f => match files[f]? with
    | none => known
    | some o => o.code.foldl (init := known) fun known fixups => fixups.foldl (init := known) fun known fx =>
      match fx.target, (field? fx.kind).any (·.2 = .func) with
      | .symbol i, true => match o.symbols[i]? with
        | some s => if s.definition = .undefined ∧ !Symbol.isLocal s then known.insertIfNew (options.means s.name) (f, i) else known
        | none => known
      | _, _ => known

/-- Select files and definitions. After the inputs, the names in `asked` can load archive members, in this order.
They are those of `--export` and `--export-if-defined`. -/
def resolveIn (asked : List String) (options : Options) (inputs : List Input) : Result Link := do
  let (pool, work) ← inputs.foldlM (init := (#[], [])) fun (pool, work) x => do
    let (pool, new) ← shelve pool x
    return (pool, new :: work)
  let names := options.undefined ++ asked ++ options.entry.toList
  let (s, pool) ← Loading.walk.run {multiple := options.multiple} pool (work.reverse.flatten ++ names.map .need)
  -- libc's destructors are looked up by name for commands that don't call its constructors themselves.
  let (s, pool) ← Loading.walk.run s pool
    ((if options.output = .library ∨ names.contains "__wasm_call_ctors" ∨ s.mentions "__wasm_call_ctors" then [] else [.need "__wasm_call_dtors"]) ++
      options.wraps.map .wrap)
  let (stubbed, s) ← loadStubs options.stubs (options.stubs.size + 1) {} s pool
  let chosen := s.names.fold (fun c name k => match k.row with
    | some r => c.insert name r
    | none => c) {}
  let supplied := s.names.fold (fun c name k => match k.supplied with
    | some x => c.insert name x
    | none => c) {}
  let needed := inputs.filterMap fun
    | .shared path .. => (path.splitOn "/").getLast?
    | _ => none
  let options := {options with exports := options.exports ++ stubbed.filter (!options.exports.contains ·)}
  return {
    options, files := s.files, listed := s.listed.toList, direct := s.direct, groups := s.groups, chosen, wanted := s.wanted
    supplied, needed, callers := callersOf options s.files }

def Options.asked (o : Options) : List String := o.exports ++ o.exportsIfDefined

/-- The Lean linker looks names up in the order in which the command gives them. -/
def resolve (options : Options) (inputs : List Input) : Result Link := resolveIn options.asked options inputs

end WasmLink.Meaning
