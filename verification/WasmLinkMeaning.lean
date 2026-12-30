import WasmLinkMeaningStart
import WasmLinkMeaningResolve

/-! What a finished module must preserve of the files it was linked from.

A link puts each `Thing` it uses at some number: an index, or an address in
memory. `Image` lists those choices. `Preserves` says that they are
consistent: every function placed at an index has the input's body
except in relocated fields, and each of those fields holds the number of the
thing that its symbol means. The same goes for data, tables and exports.
So wherever an engine goes from an export, it finds the input program.

Nothing here depends on names in the module or on the order of its contents,
and things that the exports never reach may be missing or present.

If a loader is to place the module, addresses count from the bases that it chooses. The
loader also supplies the addresses of what other modules define. -/
namespace WasmLink.Meaning
open CoreLink

/-- Something that a relocated field can lead to. -/
inductive Thing where
  /-- Defined by an input. Indices count that file's imports. -/
  | func (file index : Nat)
  | global (file index : Nat)
  | table (file index : Nat)
  | tag (file index : Nat)
  /-- A data segment. One made of strings is placed string by string, and
  `start` is where the string begins. -/
  | data (file segment start : Nat)
  /-- Left for the engine to supply. -/
  | outside (module name : String) (shape : Shape)
  /-- The table entry that is a function's address. -/
  | slot (callee : Thing)
  /-- Defined by the linker. -/
  | made (name : String)
  /-- An exported function that runs constructors, then the original function,
  then destructors. -/
  | command (callee : Thing)
  deriving DecidableEq, Hashable, Repr, Inhabited

/-- The numbers that a link gave to things. -/
structure Image where
  place : Std.HashMap Thing Nat := {}
  /-- Files whose constructors run. -/
  live : List Nat := []
  /-- The number of the table that holds function addresses. -/
  table : Nat := 0
  tableBase : Nat := 0
  /-- The thread-local block of the first thread, and what the blocks of others need. -/
  threadBase : Nat := 0
  threadSize : Nat := 0
  threadAlign : Nat := 0
  /-- Where the stack starts, growing down. -/
  stackTop : Option Nat := none
  deriving Inhabited

def Image.at (im : Image) (t : Thing) : Option Nat := im.place[t]?

def Image.places (im : Image) (p : Nat × Nat) : Bool := (im.at (.data p.1 p.2 0)).isSome

/-! ## What symbols mean -/

/-- Whether a segment's contents are strings, which may share storage. -/
def Segment.strings (s : Segment) : Bool := s.flags &&& 1 ≠ 0

def pieceStart (strings : Bool) (b : ByteArray) (offset : Nat) : Nat :=
  if !strings then 0 else
    (((List.range (min offset (b.size-1))).reverse.find? fun i => b.get! i == 0).map (·+1)).getD 0

/-- The length of a piece, with the NUL of a string. -/
def pieceSize (strings : Bool) (b : ByteArray) (start : Nat) : Nat :=
  if !strings then b.size-start else
    (((List.range (b.size-start)).find? fun i => b.get! (start+i) == 0).map (·+1)).getD (b.size-start)

/-- A data segment that a file keeps, with its facts and fields. -/
def Link.segment? (l : Link) (f s : Nat) : Option (Segment × ByteArray × List Fixup) := do
  let o ← l.files[f]?
  if l.keeps f (.data s) then
    return (← o.segments[s]?, (← o.module.data[s]?).bytes, (← o.data[s]?).toList)
  else none

/-- Whether each thread has its own copy of a segment. Older files don't have the flag, so names say it too. -/
def _root_.WasmLink.Segment.threadLocal (s : Segment) : Bool := s.flags &&& 2 ≠ 0 || s.name.startsWith ".tdata" || s.name.startsWith ".tbss"

/-- Whether each thread has its own copy of something. -/
def Link.threadLocal (l : Link) : Thing → Bool
  | .data f s _ => (l.segment? f s).any (·.1.threadLocal)
  | _ => false

/-- What a symbol refers to. -/
inductive Referent where
  | thing (t : Thing) (offset : Nat)
  /-- A fixed address. -/
  | number (n : Nat)
  /-- A weak symbol that nothing defines. -/
  | null
  /-- A function that only traps. It stands for a weak function that is
  missing, or one that a file declares with the wrong type. -/
  | trap (type : FuncType)
  deriving DecidableEq, Repr

/-- What `once` uses to initialize memory in one thread only. -/
def flagName : String := "__wasm_init_memory_flag"
/-- What sets up the block of thread-locals at an address, for a new thread. -/
def threadName : String := "__wasm_init_tls"

def madeFunctions : List String := ["__wasm_call_ctors", threadName, "__wasm_init_memory"]
def madeGlobals : List String :=
  ["__stack_pointer", "__memory_base", "__table_base", "__tls_base", "__tls_size", "__tls_align"]
def madeData : List String :=
  ["__data_end", "__heap_base", "__heap_end", "__global_base", "__dso_handle",
   "__stack_low", "__stack_high", "__wasm_first_page_end", "__rodata_start", "__rodata_end", flagName]
/-- The names that only exist with shared memory. -/
def sharedNames : List String := [threadName, "__wasm_init_memory", "__tls_size", "__tls_align", flagName]
def tableName : String := "__indirect_function_table"

def Options.madeGlobals (o : Options) : List String := if o.movable then ["__tls_base", "__tls_size", "__tls_align"] else Meaning.madeGlobals

/-- A loader's modules have no stack or heap of their own. -/
def Options.madeData (o : Options) : List String :=
  match o.output with
  | .program => Meaning.madeData
  | .pie => ["__dso_handle", "__wasm_first_page_end", "__data_end", "__rodata_start", "__rodata_end", flagName]
  | .library => ["__dso_handle", "__wasm_first_page_end", flagName]

/-- Globals that a loader supplies. -/
def loaderGlobals : List String := ["__stack_pointer", "__memory_base", "__table_base"]

/-- Names that the linker always has a definition for. -/
def Options.madeNames (o : Options) : List String :=
  madeFunctions ++ o.madeGlobals ++ o.madeData ++ [tableName]

/-- The section that `__start_x` or `__stop_x` bounds. -/
def boundOf (name : String) : String := (name.drop (if name.startsWith "__start_" then 8 else 7)).toString

/-- Names that the linker may define if no input does. -/
def isMade (o : Options) : SymbolKind → String → Bool
  | .func, n => madeFunctions.contains n
  | .global, n => o.madeGlobals.contains n
  | .data, n => o.madeData.contains n || n.startsWith "__start_" || n.startsWith "__stop_"
  | .table, n => n == tableName
  | _, _ => false

/-- Segments with a given name, in the order that programs walk them. Thread-locals have their own block whatever their names are. -/
def Link.section_ (l : Link) (name : String) : List (Nat × Nat) :=
  l.listed.flatMap fun f => ((l.files[f]?.map (·.segments.toList)).getD []).zipIdx.filterMap
    fun (s, i) => if s.name = name ∧ s.flags &&& 2 = 0 ∧ l.keeps f (.data i) then some (f, i) else none

/-- Names that the linker defines in this link if no input does. The bounds of a section that no input has are
left to a loader, if there is one. -/
def Link.makes (l : Link) (k : SymbolKind) (name : String) : Bool :=
  isMade l.options k name && (l.options.shared || !sharedNames.contains name) &&
    (!l.options.movable || l.options.madeData.contains name || k != .data || !(l.section_ (boundOf name)).isEmpty)

/-- The meaning of a definition in file `f`. -/
def Link.definition (l : Link) (f : Nat) (s : Symbol) : Result Referent :=
  match s.kind, s.definition with
  | .func, .index n => .ok (.thing (.func f n) 0)
  | .global, .index n => .ok (.thing (.global f n) 0)
  | .table, .index n => .ok (.thing (.table f n) 0)
  | .tag, .index n => .ok (.thing (.tag f n) 0)
  | .data, .absolute a _ => .ok (.number a)
  | .data, .data seg offset _ => do
    let (info, bytes, _) ← must (l.segment? f seg) s!"{s.name} is in a discarded segment"
    let start := pieceStart (Segment.strings info) bytes offset
    .ok (.thing (.data f seg start) (offset-start))
  | _, _ => .error s!"{s.name} has no usable definition"

/-- The type of a global that holds an address. -/
def Options.pointer (o : Options) (mutable : Bool) : GlobalType := ⟨if o.wide then .i64 else .i32, mutable⟩

/-- A global that a loader sets to the address of a symbol. -/
def Options.loaderAddress (o : Options) (kind : SymbolKind) (name : String) : Thing :=
  .outside (if kind = .func then "GOT.func" else "GOT.mem") name (.global (o.pointer true))

/-- The number of a loader's global is not an address. The address is what it holds. -/
def Thing.isLoaderAddress : Thing → Bool
  | .outside module _ (.global _) => module = "GOT.func" || module = "GOT.mem"
  | _ => false

/-- The type with which file `f` uses function symbol `i`. -/
def Link.declared (l : Link) (f i : Nat) : Option FuncType := do
  let o ← l.files[f]?
  let s ← o.symbols[i]?
  match s.definition, s.import_ with
  | .index n, _ => typeAt o.module (← defined? o.module isFunc o.module.functions n).type
  | .undefined, some n => match (← o.module.imports[n]?).item with
    | .func t => typeAt o.module t
    | _ => none
  | _, _ => none

/-- The type of an undefined function called `name`, for symbol `i` of file `f`. A file that calls it knows. -/
def Link.missingType (l : Link) (f i : Nat) (name : String) : Option FuncType :=
  let r := l.callers.getD name (f, i)
  l.declared r.1 r.2

/-- The meaning of symbol `s`, number `i` of file `f`, which no input defines as `name`. -/
def Link.undefined (l : Link) (f i : Nat) (s : Symbol) (name : String) : Result Referent :=
  let load : Result Referent := do
    if s.kind = .func then
      return .thing (.outside "env" name (.func (← must (l.missingType f i name) s!"unsupported type of {s.name}"))) 0
    return .thing (l.options.loaderAddress s.kind name) 0
  if l.makes s.kind name ∧ name ≠ "__wasm_init_memory" then do
    -- This is not an address in the module's own memory.
    require (!l.options.movable || name != "__wasm_first_page_end") s!"{name} has no place in a module without a fixed address"
    .ok (.thing (.made name) 0)
  else if l.options.movable ∧ s.kind = .global ∧ loaderGlobals.contains name then
    .ok (.thing (.outside "env" name (.global (l.options.pointer (name = "__stack_pointer")))) 0)
  -- One strong reference makes the weak ones count as strong too. So does `--wrap`.
  else if let some x := l.supplied[name]? then do
    require (x.kind = s.kind) s!"{s.name} has two kinds"
    load
  else match if Symbol.weak s && name == s.name then l.wanted[s.name]? else some (f, i) with
  | none =>
    -- A program at a fixed address has no way to test whether a function came later.
    if !Symbol.hidden s ∧ (l.options.movable ∨ l.options.dynamic ∧ s.kind = .data) then load else .ok .null
  | some r => do
    let o ← must l.files[r.1]? "no such file"
    let s ← must (l.symbol? r) "no such symbol"
    match s.import_.bind (o.module.imports[·]?) with
    | some imp =>
      require (Symbol.explicit s || l.options.allowUndefined || l.options.dynamic || l.options.stubs.contains name)
        s!"undefined symbol {s.name} in {o.path}"
      let shape ← must (if s.kind = .func then (l.missingType r.1 r.2 name).map .func else shape? o.module imp.item) s!"unsupported type of {s.name}"
      -- `--wrap` changes the name that a file did not spell out.
      .ok (.thing (.outside imp.module (if Symbol.explicit s then imp.name else name) shape) 0)
    | none => match s.definition with
    | .index n =>
      -- A file's own `f` under `--wrap=f`, for which nothing defines `__wrap_f`.
      let type := do typeAt o.module (← defined? o.module isFunc o.module.functions n).type
      require (l.options.allowUndefined && s.kind = .func) s!"undefined symbol {name} in {o.path}"
      .ok (.thing (.outside "env" name (.func (← must type s!"unsupported type of {s.name}"))) 0)
    | _ =>
      if l.options.dynamic ∧ s.kind = .data then return ← load
      require (l.options.allowUndefined && s.kind = .data) s!"undefined symbol {s.name} in {o.path}"
      .ok .null

/-- The meaning of symbol `i` in file `f`. -/
def Link.referent (l : Link) (f i : Nat) : Result Referent := do
  let o ← must l.files[f]? "no such file"
  let s ← must o.symbols[i]? s!"{o.path}: no symbol {i}"
  let name := l.options.means s.name
  if Symbol.isLocal s then
    require (l.defines (f, i)) s!"{o.path}: symbol {i} is in a discarded group"
    l.definition f s
  else match l.chosen[name]? with
    | some r => do
      let d ← must (l.symbol? r) "no such definition"
      require (d.kind = s.kind) s!"{s.name} has two kinds"
      l.definition r.1 d
    | none => l.undefined f i s name

/-- The type of a function that a symbol can refer to. -/
def Link.typeOf (l : Link) : Thing → Option FuncType
  | .func f n => do
    let o ← l.files[f]?
    typeAt o.module (← defined? o.module isFunc o.module.functions n).type
  | .outside _ _ (.func t) => some t
  | .made name => some ⟨if name == threadName then [if l.options.wide then .i64 else .i32] else [], []⟩
  | _ => none

/-- Whether options or flags ask to export a definition by its symbol's name. -/
def Options.shows (o : Options) (s : Symbol) : Bool :=
  Symbol.exported s || o.exportAll || o.exportDynamic && !Symbol.hidden s ||
    o.exports.contains s.name || o.exportsIfDefined.contains s.name

/-- Whether another module's definition can take the place of the one chosen for `name`. A
loader then supplies both modules with one of them. -/
def Link.replaceable (l : Link) (name : String) : Option Symbol :=
  if l.options.output != .library then none else
    l.chosen[name]?.bind fun r => (l.symbol? r).filter fun s => !Symbol.hidden s && l.options.shows s &&
      -- Without shared memory, no loader can supply a thread-local of the module's own.
      match s.definition with
      | .data segment _ _ => l.options.shared || !l.threadLocal (.data r.1 segment 0)
      | _ => true

/-- Whether a loader may give a symbol the address of another module's definition. -/
def Link.yields (l : Link) (s : Symbol) : Bool :=
  !Symbol.isLocal s && !l.options.symbolic && (l.replaceable (l.options.means s.name)).any (·.kind = s.kind)

/-- What uses of a definition that is not data go to. As in wasm-ld, only a weak one leaves
the choice to the loader. -/
def Link.used (l : Link) (f i : Nat) (t : Thing) : Thing :=
  let shape : Option Shape := match t with
    | .func .. => (l.typeOf t).map .func
    | .global g n => do
      let o ← l.files[g]?
      return .global (← defined? o.module isGlobal o.module.globals n).type
    | .tag g n => do
      let o ← l.files[g]?
      return .tag (← typeAt o.module (← defined? o.module isTag o.module.tags n))
    | _ => none
  match (l.symbol? (f, i)).filter (!Symbol.isLocal ·), shape with
  | some s, some shape =>
    let name := l.options.means s.name
    if (l.replaceable name).any Symbol.weak then .outside "env" name shape else t
  | _, _ => t

/-- The function that file `f` calls through a symbol. A missing weak
function traps, and so does one whose type is not the declared one. -/
def Link.callee (l : Link) (f i : Nat) : Result Referent := do
  let type ← must (l.declared f i) s!"symbol {i} of file {f} has no supported function type"
  match ← l.referent f i with
  | .thing t _ => .ok (if l.typeOf t = some type then .thing (l.used f i t) 0 else .trap type)
  | _ => .ok (.trap type)

/-- The type of a tag. -/
def Link.tagType (l : Link) : Thing → Option FuncType
  | .tag f n => do
    let o ← l.files[f]?
    typeAt o.module (← defined? o.module isTag o.module.tags n)
  | .outside _ _ (.tag t) => some t
  | _ => none

/-- The type with which file `f` uses tag symbol `i`. -/
def Link.tagDeclared (l : Link) (f i : Nat) : Option FuncType := do
  let o ← l.files[f]?
  let s ← o.symbols[i]?
  match s.definition, s.import_ with
  | .index n, _ => typeAt o.module (← defined? o.module isTag o.module.tags n)
  | .undefined, some n => match (← o.module.imports[n]?).item with
    | .tag t => typeAt o.module t
    | _ => none
  | _, _ => none

/-- The tag that file `f` throws or catches through a symbol. No code could
use one with another type, so that is an error. -/
def Link.tag (l : Link) (f i : Nat) : Result Thing := do
  let s ← must (l.symbol? (f, i)) "no such symbol"
  require (s.kind = .tag) s!"{s.name} is not a tag"
  let type ← must (l.tagDeclared f i) s!"unsupported type of {s.name}"
  match ← l.referent f i with
  | .thing t _ =>
    let t := l.used f i t
    require (l.tagType t = some type) s!"tag type mismatch: {s.name}"
    .ok t
  | _ => .error s!"{s.name} is missing"

/-- What the field of a fixup must hold. -/
inductive Claim where
  /-- The number of a thing, plus an offset less a base. -/
  | thing (t : Thing) (offset : Int)
  | number (n : Int)
  /-- The number of an equal type. -/
  | type (t : FuncType)
  /-- The number of a global that holds an address while the program runs. -/
  | loaded (t : Thing) (offset : Nat)
  /-- The same, for an address that counts from the module's base. Modules export those. -/
  | pointer (t : Thing) (offset : Nat)
  | fixedPointer (n : Nat)
  /-- Anything, as the module stores an address here before the program runs. -/
  | stored (here : Nat) (t : Thing) (offset : Int)
  /-- A number, which the module may also store here before the program runs. -/
  | storable (here : Nat) (n : Int)
  /-- The number of a global that holds the address of the running thread's copy. -/
  | threadPointer (t : Thing) (offset : Nat)
  /-- The number of a constant global that holds an offset in each thread's block. -/
  | threadOffset (t : Thing) (offset : Nat)
  /-- The number of a function that only traps. -/
  | trap (type : FuncType)
  /-- The address of one, less a base. A weak reference may find null instead,
  as if the function whose type it gets wrong were missing. -/
  | trapAddress (type : FuncType) (base : Nat) (weak : Bool)
  deriving DecidableEq, Repr

/-- Whether file `f` has a direct call through symbol `i`. -/
def Link.calls (l : Link) (f i : Nat) : Bool :=
  (l.files[f]?).any fun o => o.code.any fun fixups => fixups.any fun fx =>
    fx.target = .symbol i && (field? fx.kind).any (·.2 = .func)

/-- What a symbol's address is. A file that only takes the address of a
function need not know its type, and Clang then declares it as `void()`. So
the type matters only if the file calls the function too.

A loader supplies the address of what other modules define or can replace, unless
code counts from the module's own base with `near`. -/
def Link.address (l : Link) (f i : Nat) (near : Bool := false) : Result Referent := do
  let s ← must (l.symbol? (f, i)) "no such symbol"
  let name := l.options.means s.name
  if !near ∧ !Symbol.isLocal s ∧ !l.options.symbolic ∧ (l.replaceable name).any (·.kind = s.kind) then
    return .thing (l.options.loaderAddress s.kind name) 0
  if s.kind = .func then
    match ← l.referent f i with
    | .thing t@(.outside ..) _ =>
      let load := l.options.movable ∨ l.options.dynamic ∨ (l.supplied[name]?).isSome
      .ok (.thing (if load then l.options.loaderAddress s.kind name else .slot t) 0)
    | .thing t _ => match ← l.callee f i with
      | .trap type => .ok (if l.calls f i then .trap type else .thing (.slot (l.used f i t)) 0)
      | _ => .ok (.thing (.slot (l.used f i t)) 0)
    | r => .ok r
  else
    require (s.kind = .data) s!"{s.name} has no address"
    l.referent f i

/-- A bound of a section that has nothing in the module may be left to the loader too. -/
def Link.vacated (l : Link) (im : Image) : Thing → Thing
  | .made name =>
    let there := l.options.loaderAddress .data name
    if l.options.movable ∧ !l.options.madeData.contains name ∧ im.at (.made name) = none ∧ (im.at there).isSome ∧
        (l.section_ (boundOf name)).all (!im.places ·) then there else .made name
  | t => t

/-- The claim that a relocation record in file `f` makes about a field
of data at address `here`, or of code. An absent weak symbol has address zero whatever the addend. -/
def Link.claim (l : Link) (im : Image) (f : Nat) (here : Option Nat) (fx : Fixup) : Result Claim := do
  let (_, role) ← must (field? fx.kind) s!"unsupported relocation type {fx.kind}"
  match role, fx.target with
  | .type, .type n =>
    let o ← must l.files[f]? "no such file"
    .ok (.type (← must (typeAt o.module n) s!"unsupported type {n}"))
  | .type, .symbol _ => .error "type relocation with a symbol"
  | _, .type _ => .error "relocation without a symbol"
  | .func, .symbol i => match ← l.callee f i with
    | .thing t _ => .ok (.thing t 0)
    | .trap type => .ok (.trap type)
    | _ => .error "call of an address"
  | .global, .symbol i =>
    let s ← must (l.symbol? (f, i)) "no such symbol"
    if s.kind = .global then named i .global else match ← l.address f i with
      | .thing t offset => .ok (
        let t := l.vacated im t
        if t.isLoaderAddress then .thing t 0
        else if l.options.shared ∧ l.threadLocal t then .threadPointer t offset
        else .loaded t offset)
      | .number a => .ok (.fixedPointer a)
      | .null => .ok (.fixedPointer 0)
      | .trap _ =>
        require (Symbol.weak s) "address of a function with two types"
        .ok (.fixedPointer 0)
  | .table, .symbol i => named i .table
  | .tag, .symbol i => return .thing (← l.tag f i) 0
  | .slot, .symbol i => pointer role i .func 0 false
  | .slotFromBase, .symbol i => pointer role i .func im.tableBase
  | .address, .symbol i => pointer role i .data 0 false
  -- A module at a fixed address has zero in `__memory_base`.
  | .fromBase, .symbol i => pointer role i .data 0
  | .fromThread, .symbol i =>
    pointer role i .data im.threadBase
  | .fromHere, .symbol i => pointer role i .data ((← must here "code cannot refer to its own address")+fx.offset)
where
  named (i : Nat) (kind : SymbolKind) : Result Claim := do
    let s ← must (l.symbol? (f, i)) "no such symbol"
    require (s.kind = kind) s!"{s.name} has the wrong kind for its relocation"
    match ← l.referent f i with
    | .thing t _ => .ok (.thing (l.used f i t) 0)
    | _ => .error s!"{s.name} is missing"
  constant (n : Int) : Claim := match here with
    | some here => if l.options.movable then .storable (here+fx.offset) n else .number n
    | none => .number n
  pointer (role : Role) (i : Nat) (kind : SymbolKind) (base : Nat) (near : Bool := true) : Result Claim := do
    let s ← must (l.symbol? (f, i)) "no such symbol"
    require (s.kind = kind) s!"{s.name} has the wrong kind for its relocation"
    match ← l.address f i near with
    | .thing t offset =>
      if near then
        -- A pointer that counts from its own place stays as it is, wherever the loader finds the symbol.
        require (!t.isLoaderAddress && !(role = .fromHere && l.yields s)) s!"relative address of {s.name}, which another module supplies"
      else if l.options.movable || t.isLoaderAddress then
        let here ← must here s!"relocation of type {fx.kind} cannot be used against symbol `{s.name}`; recompile with -fPIC"
        return .stored (here+fx.offset) (l.vacated im t) (offset+fx.addend)
      -- Each thread has its own copy in shared memory, so only the offset is fixed.
      let own := l.threadLocal t
      if !l.options.shared then return .thing t (offset+fx.addend-base)
      require (own || role != .fromThread) s!"{s.name} is not thread-local"
      require (!own || role != .fromHere) s!"relative address of the thread-local {s.name}"
      return .thing t (offset+fx.addend-(if own then im.threadBase else base))
    | .number a =>
      require (!near || !l.options.movable) s!"relative address of {s.name}, which has a fixed one"
      .ok (constant (a+fx.addend-base))
    | .trap type =>
      require (!l.options.movable) s!"address of {s.name}, which has two types"
      .ok (.trapAddress type base (Symbol.weak s))
    | .null =>
      -- An offset from null stays, as it does for a missing address that a loader supplies.
      if !near then return constant (if l.options.movable then fx.addend else 0)
      require (!l.options.movable) s!"relative address of missing {s.name}"
      -- Zero is null in a pointer that counts from its own place.
      if role = .fromHere then return .number 0
      -- Code adds `__table_base` to a relative slot, and must then find null.
      -- No offset from the base of thread-locals is null.
      require (base = 0 ∧ role ≠ .fromThread ∨ kind = .func) s!"relative address of missing {s.name}"
      .ok (.number (-base))

/-- The thing that a claim is about. -/
def Claim.thing? : Claim → Option Thing
  | .thing t _ | .pointer t _ | .loaded t _ | .stored _ t _ | .threadPointer t _ | .threadOffset t _ => some t
  | _ => none

/-- The address `offset` after a thing with number `n`, while the program runs. -/
def Thing.address (movable : Bool) (bits : Nat) (t : Thing) (n : Nat) (offset : Int) : Address :=
  if t.isLoaderAddress then .from bits (.given n) offset
  else .from bits (match movable, t with
    | false, _ => .fixed
    | true, .slot _ => .table
    | true, _ => .memory) (n+offset)

def addressOf (out : Module) (t : Thing) (n : Nat) (offset : Int) : Address :=
  t.address (isMovable out) (addressBits out) n offset

/-- Global `n` holds an address while the program runs. -/
def HoldsAddress (out : Module) (n : Nat) (a : Address) : Prop :=
  (startup out).global? out n = some a ∧
    ∃ g, defined? out isGlobal out.globals n = some g ∧ g.type.type = pointerType out

/-- Global `n` is as wide as an address, and starts with the given value. -/
def StartsAt (out : Module) (n value : Nat) (mutable : Bool) : Prop :=
  ∃ g, defined? out isGlobal out.globals n = some g ∧
    g.type = ⟨pointerType out, mutable⟩ ∧ constant? g.init = some value

/-- Global `n` is as wide as an address and can change. -/
def Changes (out : Module) (n : Nat) : Prop :=
  ∃ g, defined? out isGlobal out.globals n = some g ∧ g.type = ⟨pointerType out, true⟩

/-- What function `n` does with the address of a new thread's block. -/
def setup? (out : Module) (im : Image) (n : Nat) : Option Work := do
  let boot ← boot? out
  let (type, body) ← functionAt out n
  if type ≠ ⟨[pointerType out], []⟩ then none
  Work.run out ⟨(startup out).global? out, fun base => if base = .argument then some im.threadSize else none⟩ (← inlined? out body)
    {locals := [(0, ⟨.argument, 0⟩)], drops := boot.first.drops}

/-- The function that sets up a new thread, if the module has it. -/
def setup (out : Module) (im : Image) : Option Work := (im.at (.made threadName)).bind (setup? out im)

/-- What a module does before the program in it, or in a new thread, runs. -/
structure Preparation extends Startup where
  thread : Option Work

def preparation (out : Module) (im : Image) : Preparation := {startup out with thread := setup out im}

/-- The size and value of what the module stores at an address before the program needs it. That is up to each thread
in a thread-local block, and to the relocator elsewhere. -/
def Preparation.storedAt? (p : Preparation) (out : Module) (im : Image) (here : Nat) : Option (Nat × Address) :=
  if sharedMemory out = true ∧ im.threadBase ≤ here ∧ here < im.threadBase+im.threadSize then
    p.thread.bind fun e => (e.fields.lookup ⟨.argument, here-im.threadBase⟩).map (addressSize out, ·)
  else p.stored? here

def storedAt? (out : Module) (im : Image) (here : Nat) : Option (Nat × Address) :=
  (preparation out im).storedAt? out im here

/-- Byte `i` of a new block, before addresses are stored in it. -/
def Work.byte? (e : Work) (i : Nat) : Option UInt8 :=
  e.stores.findSome? fun s => if s.start.base = .argument then s.write.byte? i else none

/-- Function `n` only traps. -/
def Traps (out : Module) (n : Nat) (type : FuncType) : Prop :=
  ∃ body, functionAt out n = some (type, body) ∧ ops? body = some [.unreachable]

/-- Whether a value of `bits` bits is what a claim says. -/
def Claim.Holds (out : Module) (im : Image) (bits value : Nat) : Claim → Prop
  | .thing t offset => ∃ n, im.at t = some n ∧ (value : Int) = ((n : Int)+offset) % 2^bits
  | .number n => (value : Int) = n % 2^bits
  | .storable here n => match storedAt? out im here with
    | some a => a = (bits/8, .from (addressBits out) .fixed n)
    | none => (value : Int) = n % 2^bits
  | .type t => typeAt out value = some t
  | .pointer t offset => ∃ n, im.at t = some n ∧ StartsAt out value (n+offset) false
  | .fixedPointer n => HoldsAddress out value ⟨.fixed, n⟩
  | .loaded t offset => ∃ n, im.at t = some n ∧ HoldsAddress out value (addressOf out t n offset)
  | .stored here t offset => ∃ n, im.at t = some n ∧
      storedAt? out im here = some (bits/8, addressOf out t n offset)
  -- A loader, which `dylink.0` is for, has every thread call `__wasm_init_tls`, even the first.
  | .threadPointer t offset => ∃ n, im.at t = some n ∧ im.threadBase ≤ n+offset ∧ Changes out value ∧
      (firstValue? out value = some ⟨homeBase out, n+offset⟩ ∨ (dylink? out).isSome = true ∧ (im.at (.made threadName)).isSome = true) ∧
      ((im.at (.made threadName)).isSome = true →
        (setup out im).bind (·.sets.lookup value) = some ⟨.argument, n+offset-im.threadBase⟩)
  | .threadOffset t offset => ∃ n, im.at t = some n ∧ im.threadBase ≤ n+offset ∧
      StartsAt out value (n+offset-im.threadBase) false
  | .trap t => Traps out value t
  | .trapAddress t base weak => weak = true ∧ (value : Int) = -(base : Int) % 2^bits ∨
      ∃ i, 0 < value+base ∧ entryAt out im.table (value+base) = some i ∧ Traps out i t

/-- Whether an unsigned address is the claimed one itself, not only modulo its size: an engine adds the offset of a load or store to an
address without dropping a carry. -/
def Claim.Exact (im : Image) (value : Nat) : Claim → Prop
  | .thing t offset => ∃ n, im.at t = some n ∧ (value : Int) = n+offset
  | .number n => (value : Int) = n
  | _ => True

/-- Whether a field holds what a claim says. -/
def Claim.Fills (out : Module) (im : Image) (format : Format) (role : Role) (value : Nat) (c : Claim) : Prop :=
  c.Holds out im format.bits value ∧ (format.encoding = .uleb → role = .address → c.Exact im value)

/-- `output` is the contents that `input` stands for in file `f`. -/
def Link.Contents (l : Link) (out : Module) (im : Image) (code : Bool) (f here : Nat)
    (input : Bytes) (fixups : List Fixup) (output : Bytes) : Prop :=
  ∃ values, Same code 0 input fixups output values ∧
    ∀ p ∈ values, ∃ c format role, field? p.1.kind = some (format, role) ∧
      l.claim im f (if code then none else some here) p.1 = .ok c ∧ c.Fills out im format role p.2

/-! ## Constructors and exports -/

/-- Whether a file's list of constructors has this one. A local function goes with its discarded group: the file
that keeps the group lists its own copy. Any other symbol is a name, and runs what the link chose for it. -/
def Link.lists (l : Link) (r : Row) : Bool := l.defines r || (l.symbol? r).any (!Symbol.isLocal ·)

/-- Constructors in the order that they run: by priority, then file by file.
Each is a file and a symbol. -/
def Link.constructors (l : Link) : List Row :=
  let all := l.listed.flatMap fun f =>
    ((l.files[f]?.map (·.inits)).getD []).filterMap fun (priority, s) =>
      if l.lists (f, s) then some (priority, f, s) else none
  (all.mergeSort fun a b => a.1 ≤ b.1).map (·.2)

/-- Whether a constructor runs, given the live files and what else the module has. A file that is not live keeps none of its own. But if its
constructor is a name for a function that the module has anyway, as when files share an inline one, then the function runs for this file too. -/
def Link.runs (l : Link) (live : List Nat) (kept : Thing → Bool) (r : Row) : Bool :=
  live.contains r.1 || match l.referent r.1 r.2 with
    | .ok (.thing (.func f i) _) => kept (.func f i)
    | _ => false

/-- The constructors that run. -/
def Link.running (l : Link) (live : List Nat) (kept : Thing → Bool) : List Row := l.constructors.filter (l.runs live kept)

/-- Whether the module has a thing. -/
def Image.has (im : Image) (t : Thing) : Bool := (im.at t).isSome

/-- Call one constructor, dropping any results. `stub` numbers the functions that trap
in place of missing weak constructors. -/
def Link.construct (l : Link) (im : Image) (stub : Row → Option Nat) (r : Row) : Option (List Op) :=
  match l.callee r.1 r.2 with
  | .ok (.thing t _) => do
    let type ← l.typeOf t
    if type.params = [] then return .call (← im.at t) :: type.results.map fun _ => .drop else none
  | .ok (.trap type) => if type.params = [] then return .call (← stub r) :: type.results.map fun _ => .drop else none
  | _ => none

/-- Call the constructors. -/
def Link.construction (l : Link) (im : Image) (stub : Row → Option Nat) : Option (List Op) :=
  ((l.running im.live im.has).mapM (l.construct im stub)).map (·.flatten)

/-- `stub` numbers functions that only trap. -/
def Link.Stubs (l : Link) (out : Module) (im : Image) (stub : Row → Option Nat) : Prop :=
  ∀ r ∈ l.running im.live im.has, ∀ t n, l.callee r.1 r.2 = .ok (.trap t) → stub r = some n → n < 2^32 ∧ Traps out n t

/-- The destructors to run after a command, if libc has any. -/
def Link.destructors (l : Link) : Option Thing :=
  l.chosen["__wasm_call_dtors"]?.bind fun r => (l.symbol? r).bind fun s =>
    match l.definition r.1 s with
    | .ok (.thing t _) => some t
    | _ => none

/-- Whether an input or option arranges to run the constructors itself.
`--export-all` does, as it exports the function that runs them. -/
def Link.callsConstructors (l : Link) : Bool :=
  let o := l.options
  o.exportAll || (o.undefined ++ o.exports ++ o.exportsIfDefined ++ o.entry.toList).contains "__wasm_call_ctors" ||
  l.files.any fun o => o.symbols.any fun s => s.name == "__wasm_call_ctors"

/-- Whether exported functions have to run constructors and destructors. Whoever loads a
library or a program without a fixed address calls `__wasm_call_ctors`. -/
def Link.wrapsCommands (l : Link) (live : List Nat) (kept : Thing → Bool) : Bool :=
  !l.options.movable && !l.callsConstructors && (!(l.running live kept).isEmpty || l.destructors.isSome)

/-- What an exported name can stand for. An `export_name` attribute gives a
function another name, which its file lists as an export. -/
def Link.exported (l : Link) (name : String) : List Referent :=
  let renamed := (List.range l.files.size).flatMap fun f =>
    ((l.files[f]?.map (·.module.exports.toList)).getD []).filterMap fun e =>
      if e.name = name ∧ e.space = .func ∧ l.keeps f (.func e.index) then
        some (.thing (.func f e.index) 0) else none
  let defined := (l.chosen[name]?.bind fun r => (l.symbol? r).bind fun s =>
    (l.definition r.1 s).toOption).toList
  let made := if l.chosen.contains name then [] else
    [SymbolKind.func, .global, .data, .table].filterMap fun k =>
      -- A start function can also be what clears an imported memory.
      if l.makes k name || name == "__wasm_init_memory" && k == .func then some (.thing (.made name) 0) else none
  renamed ++ defined ++ made

/-- What the index of an export must be, given what its name refers to and
whether functions are wrapped. That takes a look at every symbol to find out,
so callers do it once for all exports. The host sees thread-locals as offsets from `__tls_base`. -/
def Link.exportClaim (l : Link) (wraps : Bool) (space : Space) : Referent → Option Claim
  | .thing t offset => match space, t with
    | .func, .func .. => some (.thing (if wraps then .command t else t) 0)
    -- Constructors must not run before `__wasm_init_tls` has made the thread-locals that they use.
    | .func, .made n => if isMade l.options .func n then some (.thing t 0) else none
    | .global, .global .. => some (.thing t 0)
    | .global, .made n =>
      if isMade l.options .global n then some (.thing t 0) else if isMade l.options .data n then some (.pointer t 0) else none
    | .global, .data .. => some (if l.threadLocal t then .threadOffset t offset else .pointer t offset)
    | .table, .table .. => some (.thing t 0)
    | .table, .made n => if isMade l.options .table n then some (.thing t 0) else none
    | .tag, .tag .. => some (.thing t 0)
    | _, _ => none
  | .number a => if space = .global then some (.fixedPointer a) else none
  | _ => none

def Link.exportClaims (l : Link) (wraps : Bool) (e : Export) : List Claim :=
  (l.exported e.name).filterMap (l.exportClaim wraps e.space)

/-- Whether files only refer to a name weakly. Nothing is exported by it then. -/
def Link.absent (l : Link) (name : String) : Bool :=
  !l.chosen.contains name && l.files.any fun o => o.symbols.any fun s =>
    s.name == name && s.definition == .undefined && Symbol.weak s

/-- Whether only weak references need a name, so that a loader may find nothing for it. -/
def Link.optional (l : Link) (name : String) : Bool :=
  l.absent name && !l.wanted.contains name && !l.supplied.contains name

/-- Whether a loader has to know something about the module. -/
def Link.loads (l : Link) : Bool := l.options.movable || l.options.dynamic || !l.needed.isEmpty

/-- Names that exist only if there is memory to initialize. -/
def startNames : List String := ["__wasm_init_memory", flagName]

/-- Whether an input or the linker surely defines a name. -/
def Link.has (l : Link) (name : String) : Bool :=
  l.chosen.contains name || l.options.madeNames.contains name && !startNames.contains name &&
    (l.options.shared || !sharedNames.contains name)

/-- The names that exporting a symbol gives. An `export_name` attribute replaces the
symbol's own name, also where an option asks for the symbol. -/
def Link.namesOf (l : Link) (r : Row) (s : Symbol) : List String :=
  match ((l.files[r.1]?.map (·.module.exports.toList)).getD []).filter fun e =>
      s.kind = .func ∧ e.space = .func ∧ s.definition = .index e.index with
  | [] => [s.name]
  | es => es.map (·.name)

/-- The names that an option exports by asking for a symbol. -/
def Link.asked (l : Link) (name : String) : List String :=
  match l.chosen[name]?.bind fun r => (l.symbol? r).map (r, ·) with
  | some (r, s) => l.namesOf r s
  | none => [name]

/-- Whether only a shared library has a name. wasm-ld 23 exports nothing by it, and older versions refuse the link. -/
def Link.lent (l : Link) (name : String) : Bool :=
  l.supplied.contains name && !l.chosen.contains name && [SymbolKind.func, .global, .data, .table].all fun k => !l.makes k name

/-- Names that must be exported. -/
def Link.required (l : Link) : List String :=
  l.options.memoryNames ++ (l.options.entry.toList.filter fun n => !l.lent n).flatMap l.asked ++
  (if l.options.exportAll then ["__wasm_call_ctors"] else []) ++
  (l.options.exports.filter (fun n => !l.absent n && !l.lent n && (!l.options.ignoreExports || l.has n))).flatMap l.asked ++
  (l.options.exportsIfDefined.filter l.has).flatMap l.asked ++
  l.rows.flatMap fun r => match l.symbol? r with
    | none => []
    | some s =>
      -- The compiler can flag a `static` one that is `used`, but it has no name outside its file.
      if !l.defines r ∨ Symbol.isLocal s ∨ l.chosen[s.name]? ≠ some r then []
      else if Symbol.exported s ∨ l.options.exportAll ∨ l.options.exportDynamic ∧ !Symbol.hidden s then
        l.namesOf r s
      else []

/-! ## Placed things -/

/-- A range of memory. Only strings may overlap, and only each other. -/
structure Span where
  thing : Option Thing
  start : Nat
  size : Nat
  shared : Bool
  deriving DecidableEq

/-- The memory that a thing takes. -/
def Link.span? (l : Link) (t : Thing) (n : Nat) : Option Span :=
  match t with
  | .data f s p => (l.segment? f s).map fun (info, bytes, _) =>
      ⟨some t, n, pieceSize (Segment.strings info) bytes p, Segment.strings info⟩
  | .made name => if name = flagName then some ⟨some t, n, 4, false⟩ else none
  | _ => none

/-- The alignment that a segment asks for. -/
def Link.alignment? (l : Link) : Thing → Option Nat
  | .data f s _ => (l.segment? f s).map fun (info, _, _) => 2^info.align
  | _ => none

def Link.readOnly (l : Link) : Thing → Bool
  | .data f s _ => (l.segment? f s).any fun (info, _, _) => info.name.startsWith ".rodata"
  | _ => false

def Link.stack (l : Link) (im : Image) : Option Span :=
  im.stackTop.map fun top => ⟨none, top-l.options.stackSize, l.options.stackSize, false⟩

/-- Whether a segment's flags keep it for as long as its file is live. -/
def Link.flagged (l : Link) (p : Nat × Nat) : Bool :=
  (l.files[p.1]?.bind (·.segments[p.2]?)).any fun s => s.flags &&& 4 ≠ 0

/-- Whether a definition stays though nothing leads to it, as `used` asks. That
goes for global symbols. wasm-ld ignores it on local ones and Bald does not. -/
def Link.pins (l : Link) (r : Row) : Bool :=
  (l.symbol? r).any fun s => Symbol.noStrip s && !Symbol.isLocal s && l.chosen[s.name]? == some r

/-- Whether a segment has to stay without anything leading to it. -/
def Link.retains (l : Link) (live : List Nat) (p : Nat × Nat) : Bool :=
  !l.options.gc || live.contains p.1 && l.flagged p ||
    (l.files[p.1]?.map (·.symbols)).any fun symbols => symbols.zipIdx.any fun (s, i) =>
      match s.definition with
      | .data segment _ _ => segment = p.2 && l.pins (p.1, i)
      | _ => false

/-- `Walk` places segments one after another from `a`, padded only as their
alignment needs, and ends at `b`. -/
inductive Walk (l : Link) (im : Image) : Nat → List (Nat × Nat) → Nat → Prop where
  | done : Walk l im a [] a
  | next {a n b : Nat} : l.segment? f s = some (info, bytes, fixups) →
      im.at (.data f s 0) = some n → n = (a+2^info.align-1)/2^info.align*2^info.align →
      Walk l im (n+bytes.size) rest b → Walk l im a ((f, s) :: rest) b

/-- Whether a segment consists of strings. -/
def Link.hasStrings (l : Link) (p : Nat × Nat) : Bool := (l.segment? p.1 p.2).any fun (info, _, _) => Segment.strings info

/-- Memory holds a string of segment `p` at `n`, or the whole segment if it isn't one of strings. -/
def Link.Holds (l : Link) (out : Module) (im : Image) (p : Nat × Nat) (n size : Nat) : Prop :=
  ∃ info bytes fixups, l.segment? p.1 p.2 = some (info, bytes, fixups) ∧
    if Segment.strings info then ∃ q < bytes.size, pieceStart true bytes q = q ∧ size = pieceSize true bytes q ∧
      ∀ i < size, byteAt out (n+i) = bytes.get! (q+i)
    else im.at (.data p.1 p.2 0) = some n ∧ size = bytes.size

/-- `Encloses` is for segments of which some have strings. Linkers may share these and put them in any order, but all of
them are between `a` and `b`, and besides them only zeros. -/
structure Link.Encloses (l : Link) (out : Module) (im : Image) (segments : List (Nat × Nat)) (a b : Nat) : Prop where
  order : a ≤ b
  within : ∀ p ∈ segments, ∀ q n x, im.at (.data p.1 p.2 q) = some n → l.span? (.data p.1 p.2 q) n = some x → a ≤ n ∧ n+x.size ≤ b
  strings : ∀ p ∈ segments, ∀ info bytes fixups, l.segment? p.1 p.2 = some (info, bytes, fixups) → Segment.strings info = true →
    ∀ q < bytes.size, pieceStart true bytes q = q → ∃ n, a ≤ n ∧ n+pieceSize true bytes q ≤ b ∧
      ∀ i < pieceSize true bytes q, byteAt out (n+i) = bytes.get! (q+i)
  only : ∀ x, a ≤ x → x < b → byteAt out x ≠ 0 → ∃ p ∈ segments, ∃ n size, a ≤ n ∧ n ≤ x ∧ x < n+size ∧ n+size ≤ b ∧ l.Holds out im p n size

/-- `__start_` and `__stop_` bound the segments with one name: those that
have to stay and any others that the link has kept, which are the placed ones. -/
def Link.Bounds (l : Link) (out : Module) (im : Image) (name : String) (a b : Nat) : Prop :=
  (∀ p ∈ l.section_ name, l.retains im.live p = true → im.places p = true) ∧
    if ((l.section_ name).filter im.places).any l.hasStrings then l.Encloses out im ((l.section_ name).filter im.places) a b
    else Walk l im a ((l.section_ name).filter im.places) b

/-- The address in the output that code may store to for the sake of a field. -/
def Claim.at? : Claim → Option Nat
  | .stored a _ _ | .storable a _ => some a
  | _ => none

/-- Whether code may store to an address for the sake of a field. -/
def Link.StoredIn (l : Link) (im : Image) (a : Nat) : Prop :=
  ∃ f s p n info bytes fixups fx c, im.at (.data f s p) = some n ∧
    l.segment? f s = some (info, bytes, fixups) ∧ fx ∈ fixups ∧
    l.claim im f (some n) fx = .ok c ∧ c.at? = some a

/-- Function `n` gives a new thread its own thread-locals, as they are in the first thread at the
start, and the addresses that they hold. The caller has room for `threadSize` bytes, aligned to `threadAlign`. -/
def Link.SetsUp (l : Link) (out : Module) (im : Image) (n : Nat) : Prop :=
  ∃ e, setup? out im n = some e ∧
    (0 < im.threadSize → ∃ g, im.at (.made "__tls_base") = some g ∧ e.sets.lookup g = some ⟨.argument, 0⟩) ∧
    (∀ f ∈ e.fields, l.StoredIn im (im.threadBase+f.1.offset)) ∧
    ∀ i < im.threadSize, e.byte? i = some (byteAt out (im.threadBase+i))

/-- Running function `n` runs `m`. -/
def Leads (out : Module) (n m : Nat) : Prop :=
  n = m ∨ ∃ type body code, functionAt out n = some (type, body) ∧ ops? body = some code ∧ .call m ∈ code

/-- A symbol of the linker's own holds what programs rely on. -/
def Link.Made (l : Link) (out : Module) (im : Image) (n : Nat) (name : String) : Prop :=
  match name with
  | "__wasm_call_ctors" => ∃ body code stub, functionAt out n = some (⟨[], []⟩, body) ∧
      ops? body = some code ∧ l.Stubs out im stub ∧ l.construction im stub = some code
  | "__stack_pointer" => ∃ top, im.stackTop = some top ∧ StartsAt out n top true ∧
      top%16 = 0 ∧ l.options.stackSize ≤ top ∧ top ≤ memorySize out
  | "__memory_base" => StartsAt out n 0 false
  | "__table_base" => StartsAt out n im.tableBase false
  | "__tls_base" =>
      if l.options.shared then
        Changes out n ∧ (im.threadSize = 0 ∨ firstValue? out n = some ⟨homeBase out, im.threadBase⟩)
      else if l.options.movable then im.threadSize = 0 ∨ HoldsAddress out n ⟨.memory, im.threadBase⟩
      else StartsAt out n im.threadBase false ∨ StartsAt out n im.threadBase true
  | "__tls_size" => StartsAt out n im.threadSize false
  | "__tls_align" => StartsAt out n im.threadAlign false
  | "__wasm_init_tls" => l.SetsUp out im n
  | "__wasm_init_memory" => ∃ start, out.start = some start ∧ Leads out start n
  | "__wasm_init_memory_flag" => (boot? out).map (·.flag) = some (some ⟨homeBase out, n⟩)
  | "__indirect_function_table" => n = im.table
  -- Allocators use the memory from here on, or up to here. The end of 4 GiB is 0.
  | "__heap_base" => n ≤ memorySize out ∧ (∀ top, im.stackTop = some top → top ≤ n) ∧
      ∀ t a s, im.at t = some a → l.span? t a = some s → s.start+s.size ≤ n
  | "__heap_end" => n = memorySize out%2^addressBits out
  | "__data_end" => ∀ t a s, im.at t = some a → l.span? t a = some s → s.start+s.size ≤ n
  | "__global_base" => ∀ t a s, im.at t = some a → l.span? t a = some s → n ≤ s.start
  | "__rodata_start" => ∀ t a s, im.at t = some a → l.readOnly t = true →
      l.span? t a = some s → n ≤ s.start
  | "__rodata_end" => ∀ t a s, im.at t = some a → l.readOnly t = true →
      l.span? t a = some s → s.start+s.size ≤ n
  | "__stack_high" => im.stackTop = some n
  | "__stack_low" => im.stackTop = some (n+l.options.stackSize)
  | "__dso_handle" => n ≤ memorySize out
  | "__wasm_first_page_end" => some n = (memory? out).map fun l => 2^(l.page.getD 16)
  | _ =>
    if name.startsWith "__start_" then
      ∃ stop, im.at (.made ("__stop_" ++ name.drop 8)) = some stop ∧
        l.Bounds out im (name.drop 8).toString n stop
    else if name.startsWith "__stop_" then
      ∃ start, im.at (.made ("__start_" ++ name.drop 7)) = some start ∧
        l.Bounds out im (name.drop 7).toString start n
    else False

/-- The code of an exported command. -/
def Link.IsCommand (l : Link) (im : Image) (t : Thing) (type : FuncType) (code : List Op) : Prop :=
  let arguments := (List.range type.params.length).map Op.localGet
  ∃ before run after, code = before ++ arguments ++ [run] ++ after ∧
    (l.running im.live im.has = [] ∧ before = [] ∨
      ∃ n, im.at (.made "__wasm_call_ctors") = some n ∧ before = [.call n]) ∧
    (∃ n, im.at t = some n ∧ run = .call n) ∧
    match l.destructors with
    | some d => ∃ n, im.at d = some n ∧ after = [.call n]
    | none => after = []

/-- Function `n` does nothing but call `m` with its own arguments. -/
def Forwards (out : Module) (type : FuncType) (n m : Nat) : Prop :=
  ∃ body, functionAt out n = some (type, body) ∧
    ops? body = some ((List.range type.params.length).map Op.localGet ++ [.call m])

/-- Calling function `n` runs the body of `m`. Bald leaves a call behind
when it moves a function that an edit has made too long for its place. -/
def Runs (out : Module) (type : FuncType) (n m : Nat) : Prop :=
  m = n ∨ Forwards out type n m

/-- What the finished module has at the number `n` given to a thing. -/
def Link.Placed (l : Link) (out : Module) (im : Image) (n : Nat) : Thing → Prop
  | .func f i => ∃ o g type fixups m body, l.files[f]? = some o ∧ l.keeps f (.func i) = true ∧
      defined? o.module isFunc o.module.functions i = some g ∧
      defined? o.module isFunc o.code i = some fixups ∧
      typeAt o.module g.type = some type ∧
      Runs out type n m ∧ functionAt out m = some (type, body) ∧
      l.Contents out im true f 0 g.body.toList fixups.toList body
  | .data f s p => ∃ info bytes fixups, l.segment? f s = some (info, bytes, fixups) ∧
      let size := pieceSize (Segment.strings info) bytes p
      (0 < n ∨ isMovable out = true) ∧ n+size ≤ memorySize out ∧ (p = 0 → n%2^info.align = 0) ∧
      (isMovable out = true → info.align ≤ memoryAlign out) ∧
      (Segment.strings info = true → fixups = []) ∧
      l.Contents out im false f n (bytes.toList.drop p |>.take size) fixups
        ((List.range size).map fun i => byteAt out (n+i))
  | .global f i => ∃ o g h, l.files[f]? = some o ∧
      defined? o.module isGlobal o.module.globals i = some g ∧
      defined? out isGlobal out.globals n = some h ∧ h.type = g.type ∧ SameStart g.init h.init
  | .table f i => ∃ o t, l.files[f]? = some o ∧
      defined? o.module isTable o.module.tables i = some t ∧
      defined? out isTable out.tables n = some t
  | .tag f i => ∃ o t u type, l.files[f]? = some o ∧
      defined? o.module isTag o.module.tags i = some t ∧ typeAt o.module t = some type ∧
      defined? out isTag out.tags n = some u ∧ typeAt out u = some type
  | .outside module name shape =>
      let test := match shape with
        | .func _ => isFunc | .table _ => isTable | .memory _ => isMemory
        | .global _ => isGlobal | .tag _ => isTag
      ∃ i, (importsOf out test)[n]? = some i ∧ i.module = module ∧ i.name = name ∧
        shape? out i.item = some shape
  | .slot t => (0 < n ∨ isMovable out = true) ∧ ∃ i, im.at t = some i ∧ entryAt out im.table n = some i
  | .command t => ∃ type body code, l.typeOf t = some type ∧
      functionAt out n = some (type, body) ∧ ops? body = some code ∧ l.IsCommand im t type code
  | .made name => l.Made out im n name

/-- Things whose identity programs can observe, so that two of them must
not share a number. Function bodies may be shared, but not addresses. -/
def Thing.space? : Thing → Option Space
  | .global .. => some .global
  | .table .. => some .table
  | .tag .. => some .tag
  | .slot _ => some .func
  | _ => none

def Thing.file? : Thing → Option Nat
  | .func f _ | .global f _ | .table f _ | .tag f _ | .data f _ _ => some f
  | _ => none

def Apart (a b : Span) : Prop :=
  a.start+a.size ≤ b.start ∨ b.start+b.size ≤ a.start ∨ a.size = 0 ∨ b.size = 0 ∨
    a.shared = true ∧ b.shared = true

/-- Memory and table segments go where the module's addresses count from. -/
def Based (out : Module) : Prop :=
  (∀ d ∈ out.data, ∀ i e, d.placement = .active i e → (value? out e).map (·.base) = some (homeBase out)) ∧
  ∀ s ∈ out.elements, ∀ i e, s.placement = .active i e →
    (value? out e).map (·.base) = some (if isMovable out then .table else .fixed)

/-- Nothing that is placed has any of `size` bytes from address `a`. -/
def Link.Free (l : Link) (im : Image) (a size : Nat) : Prop :=
  ∀ t n x, im.at t = some n → l.span? t n = some x → a+size ≤ x.start ∨ x.start+x.size ≤ a

/-- What runs before the program changes only globals and data that hold addresses, and sets
memory to zero as `writes` says. -/
structure Loads (l : Link) (out : Module) (im : Image) : Prop where
  start : ∃ e, (startup out).start = some e ∧ ∀ n ∈ e.globals, (importsOf out isGlobal).size ≤ n ∧
    (∀ f i, im.at (.global f i) ≠ some n) ∧
    -- Each thread has the same `__tls_base` if memory is not shared.
    ∀ name ∈ madeGlobals, name ≠ "__tls_base" → im.at (.made name) ≠ some n
  zeros : ∀ e, (startup out).start = some e → ∀ r ∈ e.zeros, r.1+r.2 ≤ memorySize out
  relocator : ∀ e, (startup out).loaded = some e → ∀ a s, e.stores[a]? = some s → l.StoredIn im a ∨
    a+s.1 ≤ memorySize out ∧ l.Free im a s.1

/-- Globals that code of the linker's own sets, at the start or in a new thread. -/
def touched (out : Module) (im : Image) : List Nat :=
  (((boot? out).map (·.first.sets)).getD [] ++
    ((setup out im).map (·.sets)).getD []).map (·.1)

/-- Whether a thing is a variable that only the program may change. -/
def Thing.variable : Thing → Bool
  | .global .. => true
  | .made name => name == "__stack_pointer"
  | _ => false

/-- How memory comes to be as `byteAt` says, once, and what more threads need. -/
structure Link.Begins (l : Link) (out : Module) (im : Image) : Prop where
  /-- With shared memory, `boot?` knows what the start function does. That never traps, and a word that
  nothing else uses keeps other threads from doing it again. -/
  boot : l.options.shared = true → ∃ b, boot? out = some b ∧ (∀ d ∈ out.data, ∀ i e, d.placement ≠ .active i e) ∧
    match b.flag with
    | some a => im.at (.made flagName) = some a.offset
    | none => b.first.stores = []
  shared : (memory? out).map (·.shared) = some l.options.shared
  untouched : ∀ g ∈ touched out im, ∀ t, im.at t = some g → t.variable = false
  /-- An imported memory can hold anything where the module does not write. A loader clears its part for it. -/
  written : isMovable out = false → (importsOf out isMemory).isEmpty = false → ∀ t n x, im.at t = some n → t.file?.isSome = true →
    l.span? t n = some x → x.size = 0 ∨ ∃ w ∈ writes out, w.start ≤ x.start ∧ x.start+x.size ≤ w.start+w.size
  /-- Thread-locals are in the block, and stay aligned in the copies of other threads. -/
  block : ∀ t n x, im.at t = some n → l.threadLocal t = true → l.span? t n = some x →
    im.threadBase ≤ x.start ∧ x.start+x.size ≤ im.threadBase+im.threadSize ∧ (l.options.shared = true →
      -- An allocator takes only powers of two.
      im.threadAlign = 2^im.threadAlign.log2 ∧
      ∀ a, l.alignment? t = some a → im.threadBase % a = 0 ∧ im.threadAlign % a = 0)

/-- `--export-all` exports these parts of wasm-ld's start-up code too. Nothing can rely on them. -/
def Link.Internal (l : Link) (e : Export) : Prop :=
  l.options.exportAll = true ∧ e.space = .func ∧ l.exported e.name = [] ∧
    e.name ∈ ["__wasm_apply_global_relocs", "__wasm_apply_global_tls_relocs", "__wasm_apply_tls_relocs", "__wasm_start"]

instance (l : Link) (e : Export) : Decidable (l.Internal e) :=
  decidable_of_iff (l.options.exportAll = true ∧ e.space = .func ∧ (l.exported e.name).isEmpty = true ∧ _) (by rw [List.isEmpty_iff]; rfl)

/-- A finished module does what the loaded files say. -/
structure Preserves (l : Link) (out : Module) (im : Image) : Prop where
  chosen : Chosen l
  /-- Every thing that has a number is there, and all that it refers to
  has a number too. -/
  placed : ∀ t n, im.at t = some n → l.Placed out im n t
  distinct : ∀ t u n s, im.at t = some n → im.at u = some n →
    t.space? = some s → u.space? = some s → t = u
  /-- Data does not overlap other data. -/
  apart : ∀ t u a b x y, im.at t = some a → im.at u = some b → t ≠ u →
    l.span? t a = some x → l.span? u b = some y → Apart x y
  /-- Nor does it overlap the stack. -/
  stack : ∀ t a x s, im.at t = some a → l.span? t a = some x → l.stack im = some s → Apart x s
  /-- The constructors of a file run if the link was told to include it, or
  if anything in it is used. -/
  direct : ∀ f ∈ l.direct, f ∈ im.live
  live : ∀ t n f, im.at t = some n → t.file? = some f → f ∈ im.live
  /-- Each export is what the inputs mean by that name. -/
  exports : ∀ e ∈ out.exports,
    (e.space = .memory ∧ e.index = 0 ∧ e.name ∈ l.options.memoryNames) ∨
    (e.space = .func ∧ e.name = relocator ∧ (startup out).loaded.isSome = true) ∨ l.Internal e ∨
      ∃ c ∈ l.exportClaims (l.wrapsCommands im.live im.has) e, c.Holds out im 32 e.index
  required : ∀ name ∈ l.required, ∃ e ∈ out.exports, e.name = name
  /-- Code without a relocation for them uses memory 0 and table 0. A file without a table symbol may have such code, if it imports a table. -/
  memory : (memory? out).map (·.wide) = some l.options.wide
  table : ∀ o ∈ l.files, (importsOf o.module isTable).size ≠ 0 → o.symbols.all (·.kind != .table) = true → im.table = 0
  movable : isMovable out = l.options.movable
  based : Based out
  /-- Nothing else runs before the exports. -/
  loads : Loads l out im
  begins : l.Begins out im

end WasmLink.Meaning
