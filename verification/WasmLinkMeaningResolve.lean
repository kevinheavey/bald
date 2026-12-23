import Std.Data.HashMap
import WasmLinkInput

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
def Symbol.explicit (s : Symbol) : Bool := s.flags &&& 0x40 ≠ 0

structure Options where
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
  /-- --wrap -/
  wraps : List String := []
  gc : Bool := true
  stackSize : Nat := 65536
  /-- What stub libraries say the host supplies, and the exports that each name needs
  in return. -/
  stubs : Std.HashMap String (List String) := {}
  /-- The names that memory is exported by. -/
  memoryNames : List String := ["memory"]
  deriving Repr, Inhabited

/-- The name that a reference to `name` means, which `--wrap` changes. -/
def Options.means (o : Options) (name : String) : String :=
  if o.wraps.contains name then "__wrap_" ++ name
  else match o.wraps.find? fun w => name == "__real_" ++ w with
    | some w => w
    | none => name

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
  deriving Inhabited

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
strong one. `resolve` takes the first that it reads. -/
structure Chosen (l : Link) : Prop where
  offered : ∀ name r, l.chosen[name]? = some r → l.offers name r = true
  best : ∀ name r s, l.offers name r = true → l.symbol? r = some s →
    ∃ c d, l.chosen[name]? = some c ∧ l.symbol? c = some d ∧ d.kind = s.kind ∧
      (Symbol.weak s = false → c = r)

def Link.rows (l : Link) : List Row :=
  (List.range l.files.size).flatMap fun f =>
    (List.range ((l.files[f]?.map (·.symbols.size)).getD 0)).map fun s => (f, s)

def bestOk (l : Link) (name : String) (r : Row) (s : Symbol) : Bool :=
  match l.chosen[name]? with
  | none => false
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
    · cases this
    rename_i c hc
    split at this
    · cases this
    rename_i d hd
    simp only [decide_eq_true_eq] at this
    exact ⟨c, d, hc, hd, this⟩

/-- What reading the inputs has found out about a name. -/
structure Known where
  /-- Whether something other than a weak reference needs it. -/
  needed : Bool := false
  /-- The first archive member that defines it. -/
  member : Option Nat := none
  row : Option Row := none
  deriving Inhabited

structure Loading where
  files : Array ObjectFile := #[]
  listed : Array Nat := #[]
  direct : List Nat := []
  groups : Std.HashMap String Nat := {}
  names : Std.HashMap String Known := {}
  wanted : Std.HashMap String Row := {}
  /-- Archive members, and whether each has been loaded. -/
  members : Array (ObjectFile × Bool) := #[]
  deriving Inhabited

abbrev Load := StateT Loading Result

mutual
/-- A strong reference, from a file or an option. -/
partial def need (name : String) : Load Unit := do
  let known := (← get).names.getD name {}
  modify fun s => {s with names := s.names.insert name {known with needed := true}}
  if known.row.isNone then if let some m := known.member then loadMember m

partial def loadMember (m : Nat) : Load Unit := do
  let some (o, false) := (← get).members[m]? | return
  modify fun s => {s with members := s.members.set! m (o, true)}
  loadFile o

partial def loadFile (o : ObjectFile) : Load Unit := do
  let f := (← get).files.size
  modify fun s => {s with
    files := s.files.push o
    groups := o.comdats.foldl (fun g c => g.insertIfNew c.name f) s.groups}
  for i in [0:o.symbols.size] do
    let sym := o.symbols[i]!
    if Symbol.isLocal sym ∨ sym.kind = .section_ then continue
    let st ← get
    let l : Link := {options := {}, files := st.files, listed := [], direct := [], groups := st.groups, chosen := {}}
    if l.defines (f, i) then
      let known := st.names.getD sym.name {}
      let replace ← match known.row with
        | none => pure true
        | some r =>
          let some old := l.symbol? r | throw "missing symbol"
          if old.kind ≠ sym.kind then throw s!"{sym.name} has two kinds of definition"
          if Symbol.weak sym then pure false
          else if Symbol.weak old then pure true
          else throw s!"duplicate symbol {sym.name} in {st.files[r.1]!.path} and {o.path}"
      if replace then
        set {st with names := st.names.insert sym.name {known with row := some (f, i)}}
    else unless Symbol.weak sym do
      modify fun s => {s with wanted := s.wanted.insertIfNew sym.name (f, i)}
      need sym.name
  modify fun s => {s with listed := s.listed.push f}
end

def offerMember (o : ObjectFile) : Load Unit := do
  let m := (← get).members.size
  modify fun s => {s with members := s.members.push (o, false)}
  for sym in o.symbols do
    if Symbol.isLocal sym ∨ sym.definition = .undefined ∨ sym.kind = .section_ then continue
    let known := (← get).names.getD sym.name {}
    if known.row.isNone ∧ known.member.isNone then
      modify fun s => {s with names := s.names.insert sym.name {known with member := some m}}
      if known.needed then loadMember m

/-- Load a file that the link includes whether or not anything needs it. -/
def loadDirect (load : Load Unit) : Load Unit := do
  let f := (← get).files.size
  load
  modify fun s => if f < s.files.size then {s with direct := f :: s.direct} else s

def loadInput : Input → Load Unit
  | .object o => loadDirect (loadFile o)
  | .archive _ members whole => for m in members do if whole then loadDirect (loadFile m) else offerMember m
  | .shared path .. => throw s!"{path}: shared modules are not supported"

/-- Load and return the exports that a used stub needs. A weak reference is a
use too, though it does not import the stub. -/
partial def loadStubs (stubs : Std.HashMap String (List String)) (done : Std.HashSet String := {}) :
    Load (List String) := do
  let s ← get
  let mut used : List String := []
  for o in s.files do
    for sym in o.symbols do
      if sym.definition ≠ .undefined ∨ Symbol.isLocal sym then continue
      if (s.names.getD sym.name {}).row.isSome then continue
      let outer := (sym.import_.bind (o.module.imports[·]?)).map (·.name)
      for name in sym.name :: outer.toList do
        if stubs.contains name ∧ !done.contains name ∧ !used.contains name then used := name :: used
  if used.isEmpty then return []
  let exports := used.flatMap fun name => stubs.getD name []
  exports.forM need
  return exports ++ (← loadStubs stubs (done.insertMany used))

def resolve (options : Options) (inputs : List Input) : Result Link := do
  let (stubbed, s) ← (do
    inputs.forM loadInput
    (options.undefined ++ options.exports ++ options.exportsIfDefined ++ options.entry.toList).forM need
    for w in options.wraps do
      if (← get).names.contains w then need ("__wrap_" ++ w)
    -- libc's destructors are looked up by name for command exports.
    need "__wasm_call_dtors"
    loadStubs options.stubs : Load (List String)).run {}
  let chosen := s.names.fold (fun c name k => match k.row with
    | some r => c.insert name r
    | none => c) {}
  let options := {options with exports := options.exports ++ stubbed.filter (!options.exports.contains ·)}
  return {options, files := s.files, listed := s.listed.toList, direct := s.direct, groups := s.groups, chosen, wanted := s.wanted}

end WasmLink.Meaning
