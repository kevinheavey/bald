import WasmLinkMeaning
import WasmLinkOptions

/-! What a finished module needs: everything that its exports, its
constructors and the symbols that must stay lead to. Following the claims
of relocated fields finds it. Nothing depends on this being complete, since
a claim about a thing that has no number fails. -/
namespace WasmLink.Meaning
open CoreLink

instance : Inhabited Claim := ⟨.number 0⟩
instance : Inhabited Referent := ⟨.null⟩

/-- An export, and what it stands for. -/
structure Offered where
  name : String
  space : Space
  what : Referent
  deriving Repr, Inhabited

/-- What the parts found so far need. -/
structure Reached where
  things : Array Thing := #[]
  seen : Std.HashSet Thing := {}
  /-- Files whose constructors stay, last first. -/
  live : List Nat := []
  /-- The types of the functions that only trap, and of those that also
  have an address. -/
  traps : Array FuncType := #[]
  trapSlots : Array FuncType := #[]
  /-- Claims that an address is in a global of the module's own. -/
  pointers : Array Claim := #[]
  /-- Whether data holds addresses that are not known until the module is loaded. -/
  stores : Bool := false
  /-- Whether thread-locals do, which each thread has to store in its own. -/
  threadStores : Bool := false
  /-- The same for an address that differs between threads. -/
  threadPointers : Array Claim := #[]
  deriving Inhabited

/-- The name that a data symbol of the linker's own ends or starts with. -/
def bounds? (name : String) : Option String :=
  if name.startsWith "__start_" then some (name.drop 8).toString
  else if name.startsWith "__stop_" then some (name.drop 7).toString
  else none

/-- What one claim leads to. -/
def Reached.claim (r : Reached) (c : Claim) : Reached × List Thing :=
  let addTrap (r : Reached) (t : FuncType) := if r.traps.contains t then r else {r with traps := r.traps.push t}
  match c with
  | .thing t _ => (r, [t])
  | .loaded t _ | .pointer t _ => ({r with pointers := r.pointers.push c}, [t])
  | .stored _ t _ => ({r with stores := true}, [t])
  | .fixedPointer _ => ({r with pointers := r.pointers.push c}, [])
  | .threadOffset t _ => ({r with pointers := r.pointers.push c}, [t])
  -- `__tls_base` comes first, since the others are set along with it.
  | .threadPointer t _ => ({r with threadPointers := r.threadPointers.push c}, [.made "__tls_base", t])
  | .trap t => (addTrap r t, [])
  | .trapAddress _ _ true => (r, [])
  | .trapAddress t _ false =>
    let r := addTrap r t
    (if r.trapSlots.contains t then r else {r with trapSlots := r.trapSlots.push t}, [])
  | .number _ | .storable .. | .type _ => (r, [])

/-- The fields of a thing, with what they claim. Bases are not known yet. -/
def Link.claims (l : Link) (t : Thing) : Result (List Claim) := do
  let through (f : Nat) (here : Option Nat) (what : String) (fixups : List Fixup) : Result (List Claim) := do
    let o ← must l.files[f]? "no such file"
    fixups.mapM fun fx => label s!"{o.path}, {what}" (l.claim {} f here fx)
  match t with
  | .func f i =>
    let o ← must l.files[f]? "no such file"
    through f none s!"function {i}" (← must (defined? o.module isFunc o.code i) s!"{o.path}: no function {i}").toList
  | .data f s _ =>
    let (info, _, fixups) ← must (l.segment? f s) "discarded segment"
    through f (some 0) info.name fixups
  | _ => return []

/-- Files that refer to a name and need it. -/
def Link.users (l : Link) (name : String) : List String :=
  l.files.toList.filterMap fun o =>
    if o.symbols.any fun s => s.name == name && s.definition == .undefined && !Symbol.weak s then some o.path else none

/-- Things that a thing leads to without a field. -/
def Link.follows (l : Link) (t : Thing) : Result (List Thing) :=
  match t with
  | .slot t => .ok [t]
  -- Start-up code sets `__tls_base` for the first thread, and this for others.
  | .data .. => .ok (if l.options.shared ∧ l.threadLocal t then [.made "__tls_base"] else [])
  | .made name => if name == threadName then .ok [.made "__tls_base"] else match bounds? name with
    | some x => do
      let parts := (l.section_ x).map fun (f, s) => Thing.data f s 0
      if parts.isEmpty then if let path :: _ := l.users name then throw s!"undefined symbol {name} in {path}"
      return .made ("__start_" ++ x) :: .made ("__stop_" ++ x) :: parts
    | none => .ok []
  | _ => .ok []

/-- The constructors of each file. -/
def Link.constructorsOf (l : Link) : Result (Std.HashMap Nat (List Claim)) :=
  l.constructors.foldlM (fun m (f, s) => do
    match ← l.callee f s with
    | .thing t _ => return m.insert f (m.getD f [] ++ [.thing t 0])
    | .trap t => return m.insert f (m.getD f [] ++ [.trap t])
    | _ => throw s!"{(l.files[f]!).path}: a constructor is not defined") {}

/-- What the constructors of a file lead to. -/
def Reached.construct (r : Reached) (claims : List Claim) : Reached × List Thing :=
  claims.foldl (fun (r, all) c => let (r, more) := r.claim c; (r, all++more)) (r, [])

partial def Link.reachFrom (l : Link) (constructors : Std.HashMap Nat (List Claim)) (r : Reached) :
    List Thing → Result Reached
  | [] => .ok r
  | t :: work => do
    if r.seen.contains t then return ← l.reachFrom constructors r work
    let mut r := {r with seen := r.seen.insert t, things := r.things.push t}
    let mut next := ← l.follows t
    if let some f := t.file? then if !r.live.contains f then
      let (r', more) := {r with live := f :: r.live}.construct (constructors.getD f [])
      r := r'
      next := more ++ next
    let own := l.options.shared && l.threadLocal t
    for c in ← l.claims t do
      let (r', more) := r.claim c
      let stored := c matches .stored ..
      r := if own then {r' with stores := r.stores, threadStores := r.threadStores || stored} else r'
      next := more ++ next
    l.reachFrom constructors r (next ++ work)

/-! ## Where to start -/

/-- What a name is exported as. -/
def Link.offer? (l : Link) (name : String) : Option Offered :=
  (l.exported name).findSome? fun r =>
    [Space.func, .global, .table, .tag].findSome? fun space =>
      if (l.exportClaim false space r).isSome then some ⟨name, space, r⟩ else none

/-- The features that inputs use, and complaints about combinations that do not go together. -/
def Link.features (l : Link) (s : Settings) : List String × List String :=
  let files := l.listed.filterMap (l.files[·]?)
  let used := files.flatMap fun o => o.features.filterMap fun (c, n) => if c = '+' ∨ c = '=' then some (n, o.path) else none
  let allowed := s.features.getD (used.map (·.1))
  let errors := if !s.checkFeatures then [] else
    (used.filterMap fun (n, path) =>
      if allowed.contains n then none else some s!"Target feature '{n}' used by {path} is not allowed.") ++
    (files.flatMap fun o => o.features.filterMap fun (c, n) =>
      if c ≠ '-' then none else (used.find? (·.1 = n)).map fun (_, path) =>
        s!"Target feature '{n}' used in {path} is disallowed by {o.path}. Use --no-check-features to suppress.") ++
    (if s.options.shared then files.filterMap fun o => if o.features.contains ('-', "shared-mem") then
        some s!"--shared-memory is disallowed by {o.path} because it was not compiled with 'atomics' or 'bulk-memory' features."
        else none else []) ++
    (if s.options.shared then ["atomics", "bulk-memory"].filterMap fun n => if allowed.contains n then none else
        some s!"'{n}' feature must be used in order to use shared memory" else []) ++
    (files.flatMap fun o => o.features.filterMap fun (c, n) =>
      if c ≠ '=' then none else (files.find? fun p => p.features.all (· ≠ ('+', n)) ∧ p.features.all (· ≠ ('=', n))).map fun p =>
        s!"Missing target feature '{n}' in {p.path}, required by {o.path}. Use --no-check-features to suppress.")
  -- A loader's globals are mutable.
  let sorted := (allowed ++ s.extraFeatures ++ if s.options.movable then ["mutable-globals"] else []).mergeSort fun a b => a ≤ b
  (sorted.foldr (fun n out => if out.head? = some n then out else n :: out) [], errors)

/-- Every export but memory, in order. Beyond what `required` lists, wasm-ld
exports names of its own when told to export everything. That includes the
stack pointer and the base of thread-locals only if the inputs allow mutable globals. Without shared memory, that base never changes. -/
def Link.offers? (l : Link) (table mutable_ : Bool) : Result (List Offered) := do
  let own := if l.options.exportAll then
      (madeFunctions ++ l.options.madeGlobals ++ l.options.madeData).filter l.has
    else if l.options.exportDynamic ∧ !l.options.movable then ["__stack_pointer"] else []
  -- `plan` drops these again if there is nothing to initialize.
  let starts := if !l.options.shared then [] else if l.options.exportAll then startNames else
    [flagName].filter (l.options.exports ++ l.options.exportsIfDefined).contains
  let extra := ((own ++ starts).filter fun n => !l.chosen.contains n && (mutable_ || n != "__stack_pointer" && (n != "__tls_base" || !l.options.shared))) ++
    if table then [tableName] else []
  let names := (l.required ++ extra).filter fun n => !l.options.memoryNames.contains n
  let (_, names) := names.foldl (fun (seen, out) n =>
    if seen.contains n then (seen, out) else (seen.insert n, n :: out)) ((∅ : Std.HashSet String), [])
  -- An `export_name` is not a symbol, so options cannot ask for one.
  let symbol (name : String) := l.chosen.contains name || l.absent name || l.lent name || name != "__wasm_init_memory" &&
    [SymbolKind.func, .global, .data, .table].any (l.makes · name)
  for name in l.options.entry do
    require (symbol name) s!"entry symbol not defined (pass --no-entry to suppress): {name}"
  for name in l.options.exports do require (symbol name || l.options.ignoreExports) s!"symbol exported via --export not found: {name}"
  names.reverse.mapM fun name => must (l.offer? name) s!"cannot export {name}"

/-- Everything that the kept parts of all files hold. -/
def Link.everything (l : Link) : List Thing :=
  l.listed.flatMap fun f => match l.files[f]? with
    | none => []
    | some o =>
      let rows (test : External → Bool) (n : Nat) (make : Nat → Nat → Thing) :=
        (List.range n).map fun i => make f ((importsOf o.module test).size+i)
      ((rows isFunc o.module.functions.size .func).filter fun
        | .func _ i => l.keeps f (.func i)
        | _ => false) ++
      ((List.range o.module.data.size).filter fun s => l.keeps f (.data s)).map (.data f · 0) ++
      rows isGlobal o.module.globals.size .global ++ rows isTable o.module.tables.size .table ++
      rows isTag o.module.tags.size .tag

/-- WASM_SYM_NO_STRIP and WASM_SEG_FLAG_RETAIN: what `used` asks to keep. -/
def Link.retained (l : Link) : List Thing :=
  (l.rows.filterMap fun r => do
    let s ← l.symbol? r
    if s.flags &&& 0x80 = 0 ∨ !l.defines r then none
    match l.definition r.1 s with
    | .ok (.thing t _) => some t
    | _ => none) ++
  l.listed.flatMap fun f => ((l.files[f]?.map (·.segments.toList)).getD []).zipIdx.filterMap
    fun (s, i) => if s.flags &&& 4 ≠ 0 ∧ l.keeps f (.data i) then some (.data f i 0) else none

/-- Whether the table stays though no code that is used calls through it. Objects from before table symbols
call through table 0, and import it without a symbol. Newer ones can flag the symbol as `used`. -/
def Link.keepsTable (l : Link) : Bool :=
  l.files.any fun o => o.symbols.any (fun s => s.kind == .table && Symbol.noStrip s) ||
    o.symbols.all (·.kind != .table) && o.module.imports.any fun i => isTable i.item

def Link.gather (l : Link) (offers : List Offered) : Result Reached := do
  let constructors ← l.constructorsOf
  let direct := if l.options.gc then l.direct else l.listed
  let (r, work) := ({live := direct} : Reached).construct (direct.reverse.flatMap fun f => constructors.getD f [])
  let mut r := r
  let mut work := work
  unless l.callsConstructors do work := work ++ l.destructors.toList
  let wraps := l.wrapsCommands [] fun _ => false
  for o in offers do
    -- Wrappers of commands get their numbers later.
    if let some c := l.exportClaim wraps o.space o.what then
      let (r', more) := r.claim c
      r := r'
      work := work ++ more.map fun | .command t => t | t => t
  work := work ++ l.retained ++ if l.options.gc then [] else l.everything
  if l.keepsTable then work := work ++ [.made tableName]
  -- A module without these two would have a fixed address.
  if l.options.movable then
    work := work ++ ["__memory_base", "__table_base"].map fun n => .outside "env" n (.global (l.options.pointer false))
  let found ← l.reachFrom constructors r work
  if l.wrapsCommands found.live found.seen.contains ∧ !(l.running found.live found.seen.contains).isEmpty then
    l.reachFrom constructors found [.made "__wasm_call_ctors"]
  else return found

/-- Whether the table of functions has 64-bit indices. wasm-ld always gives it those
for wasm64, but older versions of Clang write code for 32-bit ones. Such a file declares a narrow
table. That says nothing if no live function uses it, as files with only data declare one too. -/
def Link.wideTable (l : Link) (live : Array Thing) : Bool :=
  let narrow (o : ObjectFile) := o.module.imports.any fun i => match i.item with
    | .table t => i.name = tableName ∧ !t.limits.wide
    | _ => false
  l.options.wide && !live.any fun
    | .func f i => (l.files[f]?).any fun o => narrow o &&
        ((defined? o.module isFunc o.code i).getD #[]).any fun fx => fx.kind = 6 ∨ fx.kind = 20
    | _ => false

/-- Whether C could spell a name, which gives a section `__start_` and `__stop_`. -/
def isIdentifier (name : String) : Bool :=
  let letter (c : Char) := c.isAlpha || c == '_'
  name.toList.head?.any letter && name.toList.all fun c => letter c || c.isDigit

/-- `--export-all` also exports the bounds of the sections that were kept. `--export-if-defined` can ask for
some of them, and Emscripten reads JavaScript from there. -/
def Link.offerBounds (l : Link) (offers : List Offered) (r : Reached) : List Offered × Reached :=
  let sections := r.things.foldl (fun names t => match t with
    | .data f s _ => match l.segment? f s with
      | some (info, _) => if isIdentifier info.name ∧ info.flags &&& 2 = 0 ∧ !names.contains info.name then names.push info.name else names
      | none => names
    | _ => names) #[]
  let bounds := (sections.toList.flatMap fun x => ["__start_" ++ x, "__stop_" ++ x]).filter fun n =>
    !l.chosen.contains n && (l.options.exportAll || l.options.exportsIfDefined.contains n)
  (offers ++ (bounds.filter fun n => offers.all (·.name != n)).map fun n => ⟨n, .global, .thing (.made n) 0⟩,
    bounds.foldl (fun r n => if r.seen.contains (.made n) then r else
      {r with seen := r.seen.insert (.made n), things := r.things.push (.made n)}) r)

/-- The symbols that a file has direct calls through. -/
def called (o : ObjectFile) : Std.HashSet Nat :=
  o.code.foldl (fun s fixups => fixups.foldl (fun (s : Std.HashSet Nat) fx =>
    match fx.target with
    | .symbol i => if (field? fx.kind).any (·.2 = .func) then s.insert i else s
    | _ => s) s) {}

/-- Calls that do not agree with the type of the function they reach. -/
def Link.mismatches (l : Link) : List String :=
  (List.range l.files.size).flatMap fun f =>
    let o := l.files[f]!
    let called := called o
    (List.range o.symbols.size).filterMap fun i =>
      if !called.contains i then none else
      match l.referent f i, l.callee f i with
      | .ok (.thing ..), .ok (.trap _) => some s!"function signature mismatch: {o.symbols[i]!.name}, called in {o.path}"
      | _, _ => none

end WasmLink.Meaning
