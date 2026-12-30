import SystemLinkLive
import CoreLinkLoop

/-! Decide how each reference is satisfied: by a fixed address, a GOT
or PLT entry, a copy of library data or a relocation left to the loader.
No addresses are known yet, so placement cannot change a decision. -/
namespace SystemLink
open Std

/-- A place that a dynamic relocation writes. -/
inductive Spot where
  | field (atom offset : Nat)
  /-- A word of .got. -/
  | table (word : Nat)
  /-- The jump slot of a PLT entry. -/
  | jump (entry : Nat)
  | copy (index : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- A value stored by the linker, or added by the loader. -/
inductive Amount where
  | zero
  | constant (value : Int)
  /-- The address of a symbol plus an addend. -/
  | address (key : Key) (addend : Int)
  /-- The resolver of an indirect function. -/
  | resolver (key : Key)
  /-- A thread-local symbol relative to the TLS template. -/
  | template (key : Key)
  /-- The same with the bias of `__tls_get_addr`. -/
  | block (key : Key)
  /-- The symbol relative to the thread pointer. -/
  | thread (key : Key)
  /-- What the loader has to add to the address of the function of this PLT
  entry, on machines where the slot holds a distance. -/
  | entry (index : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- One dynamic relocation. -/
structure Action where
  spot : Spot
  request : LoaderRequest
  symbol : Option Key
  addend : Amount
  deriving DecidableEq, Repr, Inhabited

/-- Storage in the executable for data defined by a library. Every
name of the same library address shares it. -/
structure Copy where
  library : Nat
  value : Nat
  size : Nat
  /-- Bytes that the program can use there, if its tentative storage was larger. -/
  room : Nat := 0
  align : Nat
  readonly : Bool
  /-- The symbol named by the copy relocation. -/
  key : Key
  deriving Inhabited, Repr

/-- `x` for `x@@V`, the default version of `x`. -/
def defaultOf (name : List Nat) : Option (List Nat) :=
  let base := name.takeWhile (· != 64)
  if [64,64].isPrefixOf (name.drop base.length) then some base else none

/-- Whether an option names the symbol for export. `x` lists `x@@V`, too. GNU ld needs a wildcard for that (PR ld/34958), and
compares patterns with the whole name, as it does for `x@V`. LLD has no wildcards for `x@@V`. -/
def listed (o : Options) (name : String) : Bool :=
  -- Convert the name once, and only if there is something to compare it with.
  !o.patterns.isEmpty &&
    let whole := letters name
    let base := defaultOf whole
    o.patterns.any fun p =>
      let plain := match p with
        | .literal _ => true
        | .cppLiteral _ => o.lazy
        | _ => false
      base.any (fun n => plain && p.test n) || !(o.lazy && base.isSome) && p.test whole

/-- What options for data name. GNU ld looks for a type of data, and LLD for one that is not a function. -/
def isData (o : Options) (kind : Nat) : Bool := if o.lazy then kind != 2 && kind != 10 else kind == 1 || kind == 5

/-- The names that a library symbol has for a program. A program publishes its definition of such a name, whether to
satisfy a reference or to take the place of the library's definition. A version
kept for old programs only stands for the same version here. LLD also looks for the default version by both names. -/
def SharedSymbol.mentions (lld : Bool) (s : SharedSymbol) : List String :=
  if s.defined && !s.hidden then if lld then [s.name,s.wanted] else [s.name] else [s.wanted]

/-- A library around the program knows this name. -/
def Resolved.Known (r : Resolved) (lld : Bool) (n : String) : Prop :=
  ∃ lib, (lib ∈ r.libraries ∨ lib ∈ r.outside) ∧ ∃ s ∈ lib.symbols, n ∈ s.mentions lld

/-- All such names. -/
def mentioned (lld : Bool) (r : Resolved) : HashSet String :=
  .ofList ((r.libraries.toList ++ r.outside).flatMap fun l => l.symbols.toList.flatMap (·.mentions lld))

/-- The name of a global as its definition has it, such as `x@@V` for `x`. -/
def written (l : Linkage) (k : Key) : String := (l.definition k).elim l.source.globals[k]!.name (·.2.name)

/-- One is the type of a function and the other that of data. A symbol without a type is neither. -/
def otherKind (a b : Nat) : Bool := a != 0 && b != 0 && (a == 2 || a == 10) != (b == 2 || b == 10)

/-- A library around the program refers to this name, or has a definition of it that can be of the same kind as one of the type `kind`. -/
def Resolved.Shares (r : Resolved) (kind : Nat) (n : String) : Prop :=
  ∃ lib, (lib ∈ r.libraries ∨ lib ∈ r.outside) ∧ ∃ s ∈ lib.symbols, n ∈ s.mentions false ∧ (s.defined = true → otherKind s.kind kind = false)

/-- All such names. -/
def suited (r : Resolved) (kind : Nat) : HashSet String :=
  .ofList ((r.libraries.toList ++ r.outside).flatMap fun l => l.symbols.toList.flatMap fun s =>
    if s.defined && otherKind s.kind kind then [] else s.mentions false)

/-- Regular definitions that can be in the dynamic symbol table, if `used` has the names that a library makes a program export. It gets the type of the definition. -/
def exportedFor (o : Options) (l : Linkage) (used : Nat → HashSet String) : List Key :=
  if o.static then [] else
  (List.range l.source.globals.size).filter fun k =>
    let g := l.source.globals[k]!
    let used := used (((l.definition k).map (·.2.kind)).getD 0)
    (g.visibility == 0 || g.visibility == 3) &&
      (match l.place k with
        -- GNU ld also exports symbols of sections that are not in memory. Nothing can use them.
        | .inside f n _ => l.source.files[f]!.sections[n]!.alloc
        | .absolute _ | .layout _ => true
        | _ => false) &&
      -- `x@@V` has one row, under its plain name.
      (!CoreLink.Split.has g.name '@' || match l.definition k with
        | some (_,s) => s.name == g.name
        | none => true) &&
      (o.kind == .shared || o.exportDynamic || used.contains g.name ||
        -- For GNU ld, `x@@V` also answers to `x@V`.
        !o.lazy && ((l.definition k).any fun (_,s) => (definedNames s.name).any used.contains) ||
        o.exportData && (l.definition k).any (fun (_,s) => isData o s.kind) || listed o (written l k))

/-- The definitions that others may find: those that some library mentions. -/
def exportable (o : Options) (l : Linkage) : List Key :=
  let all := mentioned o.lazy l.source
  exportedFor o l fun _ => all

/-- The definitions that others have to find. If all libraries with the name have it as the other kind, a function where the program has data or the other way around,
GNU ld exports it only in some orders of the files: not if the program's definition comes first or is tentative, and not if the library's has a version. We leave it out.
A library then uses its own function, and does not land in a variable of the program. LLD exports the name in any case. -/
def exported (o : Options) (l : Linkage) : List Key :=
  if o.lazy then exportable o l else
    let (all,functions,data) := (mentioned false l.source,suited l.source 2,suited l.source 1)
    exportedFor o l fun kind => if kind == 0 then all else if kind == 2 || kind == 10 then functions else data

/-- The types and sizes that the inputs give symbols of this name. -/
def Resolved.namesakes (r : Resolved) (name : String) : List (Nat × Nat) :=
  (r.files.toList.flatMap fun f => (f.symbols.toList.filter fun y => y.binding != 0 && (definedNames y.name).contains name).map fun y => (y.kind,y.size)) ++
    r.libraries.toList.flatMap fun l => (l.symbols.toList.filter (·.name == name)).map fun y => (y.kind,y.size)

structure Plan where
  options : Options
  link : Linkage
  atoms : Array Atom
  /-- GOT entries with the word at which each starts. -/
  slots : Array (Slot × Key × Nat) := #[]
  slotAt : HashMap (Slot × Key) Nat := {}
  words : Nat := 0
  /-- Entries for loader-bound functions, then local indirect ones. -/
  calls : Array Key := #[]
  resolvers : Array Key := #[]
  /-- PLT entries whose address stands for the function itself. -/
  canonical : HashSet Key := {}
  copies : Array Copy := #[]
  copyAt : HashMap (Nat × Nat) Nat := {}
  /-- Relocations of input fields. -/
  fields : Array Action := #[]
  staticThread : Bool := false
  deriving Inhabited

namespace Plan
variable (p : Plan)

def machine := p.options.machine
def shared := p.options.kind == .shared
def place (k : Key) := p.link.place k
def label (k : Key) := p.link.name k

def visibility (k : Key) : Nat :=
  if p.link.isGlobal k then p.link.source.globals[k]!.visibility else 2

def libraryRow (k : Key) : Option SharedSymbol :=
  match p.place k with
  | .shared l i => some p.link.source.libraries[l]!.symbols[i]!
  | _ => none

/-- The ELF symbol type of the selected definition. -/
def kind (k : Key) : Nat :=
  match p.libraryRow k, p.link.definition k with
  | some s, _ => s.kind
  | _, some (_,s) => s.kind
  | _, _ => 0

def function (k : Key) : Bool := p.kind k == 2 || p.kind k == 10
def weak (k : Key) : Bool := p.link.source.globals[k]!.weak

/-- Named by an option as open to interposition. GNU ld also leaves thread-local names open if a list names others,
and indirect functions with any option. LLD does not count these as functions. -/
def open' (k : Key) : Bool :=
  p.options.exportData && isData p.options (p.kind k) || listed p.options (p.label k) ||
    !p.options.lazy && p.kind k == 6 && (p.options.exportData || !p.options.patterns.isEmpty) ||
    p.kind k == 10 && (!p.options.lazy || p.options.symbolic matches .functions | .nonWeakFunctions)

/-- The command has a library, even if the output doesn't need it. -/
def joins : Bool := !p.link.source.libraries.isEmpty || !p.link.source.outside.isEmpty

/-- With `-z dynamic-undefined-weak`, LLD and Bald leave this missing weak name of a PIE to the loader, although the command has no library.
The Lean linker sets it to zero, as without the option. So a claim about LLD mode has to leave out a command with the option that has such a name. -/
def exempt (k : Key) : Bool :=
  p.options.lazy && p.options.kind == .pie && !p.joins && p.link.isGlobal k && p.place k == .missing && p.visibility k == 0

/-- Whether the loader chooses the definition. This includes weak
names which no input defines, unless there is no loader. In a program without any library, LLD sets them to zero. -/
def dynamic (k : Key) : Bool :=
  p.link.isGlobal k &&
    match p.place k with
    | .shared .. => true
    | .missing => p.visibility k == 0 && !p.options.alone && !p.options.weakNull && (!p.options.lazy || p.shared || p.joins)
    | _ => p.shared && p.visibility k == 0 &&
      match p.options.symbolic with
      | .none => true
      | .all => p.open' k
      | .functions => p.open' k || p.kind k == 6 || isData p.options (p.kind k)
      | .nonWeak => p.open' k || p.weak k
      | .nonWeakFunctions => p.open' k || p.weak k || p.kind k == 6 || isData p.options (p.kind k)

def indirect (k : Key) : Bool := !p.dynamic k && p.kind k == 10

/-- Whether the address follows the load bias. -/
def moves (k : Key) : Bool :=
  p.options.kind.pic && match p.place k with
    | .inside .. | .layout true => true
    | _ => false

def threadLocal (k : Key) : Bool :=
  p.kind k == 6 || match p.place k with
    | .inside f n _ => p.link.source.files[f]!.sections[n]!.tls
    | .layout _ => p.label k == moduleBase
    | _ => false

/-- What a reference adds to the plan. Reading a plan and changing it are
separate steps, so that its tables can grow in place: one copy for each
relocation would make a large link quadratic. -/
inductive Need where
  | slot (s : Slot) (k : Key)
  | call (k : Key)
  /-- Every use of a local indirect function refers to its PLT entry. -/
  | resolver (k : Key)
  | canonical (k : Key)
  | copy (c : Copy)
  | field (a : Action)

def addSlot (s : Slot) (k : Key) : Plan :=
  let k := if s == .module then 0 else k
  if p.slotAt.contains (s,k) then p else
    let word := p.words
    {p with slots := p.slots.push (s,k,word), slotAt := p.slotAt.insert (s,k) word
            words := word+s.words, staticThread := p.staticThread || s == .threadOffset}

/-- If the address of a function is that of its PLT entry, only a jump slot leads past the entry.
Otherwise SPARC uses a GOT entry, as the loader calls resolvers wrongly for a distance. -/
def distant (k : Key) : Bool := p.machine.distant && p.canonical.contains k

def addCall (k : Key) : Plan :=
  if p.calls.contains k then p else {p with calls := p.calls.push k}

def addResolver (k : Key) : Plan :=
  if !p.indirect k || p.resolvers.contains k then p else {p with resolvers := p.resolvers.push k}

def add : Need → Plan
  | .slot s k => p.addSlot s k
  | .call k => p.addCall k
  | .resolver k => p.addResolver k
  | .canonical k => {p with canonical := p.canonical.insert k}
  | .copy c =>
    let i := p.copies.size
    {p with copyAt := p.copyAt.insert (c.library,c.value) i, copies := p.copies.push c}
  | .field a => {p with fields := p.fields.push a}

def needCopy (l i : Nat) (k : Key) : Result (List Need) := do
  let lib := p.link.source.libraries[l]!
  let s := lib.symbols[i]!
  if p.copyAt.contains (l,s.value) then return []
  require p.options.copies s!"{s.name} from {lib.path} needs a copy, recompile with -fPIC"
  require (s.kind ≤ 1 && s.size > 0) s!"cannot copy {s.name} from {lib.path}, recompile with -fPIC"
  require (s.visibility != 3) s!"cannot copy protected {s.name} from {lib.path}, recompile with -fPIC"
  let same := lib.symbols.filter fun x => x.defined && x.value == s.value && x.kind ≤ 1
  -- Library sections align their data. Without its section, the address
  -- itself bounds the alignment that its users can rely on.
  let align := (List.range 7).foldl (fun a n => if s.value % 2^n == 0 then 2^n else a) 1
  let longest := (same.filter fun x => x.size > s.size).foldl (init := k) fun best x =>
    match p.link.source.index[x.request]? with
    | some j => match p.link.source.globals[j]!.owner with
      | .shared m n => if m == l && lib.symbols[n]!.value == s.value && lib.symbols[n]!.size > ((p.libraryRow best).map (·.size)).getD 0
          then j else best
      | _ => best
    | none => best
  let (room,least) := p.link.source.replaces l s.value
  let c : Copy := {library := l, value := s.value, size := same.foldl (fun n x => max n x.size) 0, room, align := max align least
                   readonly := lib.readonly.any fun (a,b) => a ≤ s.value && s.value < b, key := longest}
  return [.copy c]

/-- Code or read-only data holds the address of a name bound by the
loader. Give it a fixed address inside the executable. -/
def fix (what : Unit → String) (k : Key) : Result (List Need) := do
  require (!p.shared) s!"{what ()} cannot refer to {p.label k}, recompile with -fPIC"
  match p.place k with
  | .shared l i =>
    let kind := p.link.source.libraries[l]!.symbols[i]!.kind
    require (kind != 10 || !p.machine.distant) s!"{what ()} cannot hold the address of the indirect function {p.label k}, recompile with -fPIC"
    if kind == 2 || kind == 10 then return [.call k,.canonical k]
    p.needCopy l i k
  | _ =>
    require (!p.options.kind.pic) s!"{what ()} cannot refer to undefined {p.label k}, recompile with -fPIC"
    return []

/-- `__start_x` or `__stop_x` of a section that is not loaded. GNU ld, LLD and Bald give it the offset in the section, which no program can use. We refuse the link. -/
def idle (k : Key) : Bool := p.link.source.files.any fun f => f.sections.any fun d => !d.alloc && d.flags &&& 0x80000000 == 0 &&
  (p.link.name k == "__start_" ++ d.name || p.link.name k == "__stop_" ++ d.name) && Resolved.identifier d.name

/-- Some object cannot do without the name, nothing defines it, and this file cannot leave it to other modules. -/
def lacks (k : Key) : Bool := p.link.isGlobal k && p.place k == .missing && p.link.source.globals[k]!.strong &&
  !(p.shared && !p.options.defs && p.link.source.globals[k]!.visibility == 0) && !p.idle k

/-- The symbol of a relocation is one that the output has. -/
def checkTarget (file : ObjectFile) (what : Unit → String) (k : Key) : Result Unit := do
  let place := p.place k
  if p.link.isGlobal k then
    let g := p.link.source.globals[k]!
    if place == .missing then
      -- Another file can supply a plain name later, but a version comes from a library of this link.
      require (!(p.shared && g.name.contains '@') && (!g.strong || (p.shared && !p.options.defs && g.visibility == 0)))
        s!"{file.path}: undefined reference to `{g.name}'"
    if let .layout _ := place then
      -- A static program has no dynamic section, and only a weak reference can do without.
      require (!(p.options.static && g.name == "_DYNAMIC" && g.strong)) s!"{file.path}: undefined reference to `_DYNAMIC'"
    if let .shared l _ := place then
      require (g.visibility == 0) s!"{file.path}: hidden symbol {g.name} is defined in {p.link.source.libraries[l]!.path}"
  if let .inside f n _ := place then
    require (!p.link.source.dropped[f]!.contains n && p.link.source.files[f]!.sections[n]!.alloc)
      s!"{what ()} refers to {p.label k} in a discarded section"

/-- The name, the size and the used offset of a mergeable section, if a relocation uses the symbol of that section for a place behind its end. No entry is
there. GNU ld warns and uses the end, and LLD and Bald refuse the link. Only for x86-64, where the file is checked for it.
A distance in code counts from the end of its field, so that `mov .rodata.c+25(%rip),%eax` with the addend 21 means offset 25. -/
def behind (file : ObjectFile) (a : Atom) (r : Reloc) (rule : Rule) (k : Key) : Option (String × Nat × Int) := do
  guard (p.machine == .x86 && rule.value.slot.isNone && rule.value != .size && (file.symbols[r.symbol]?).any (·.kind == 3))
  let .inside f n off := p.place k | none
  let d := p.link.source.files[f]!.sections[n]!
  let to := off+r.addend+(if rule.value == .branch || rule.value == .relative && a.data.code then 4 else 0)
  guard (d.flags &&& 0x10 != 0 && (d.size:Int) < to)
  return (d.name,d.size,to)

/-- What a relocation needs that has no GOT entry. -/
def direct (atom : Nat) (a : Atom) (r : Reloc) (rule : Rule) (what : Unit → String) (k : Key) : Result (List Need) := do
  let dynamic := p.dynamic k
  let own := Need.resolver k
  match rule.value with
  | .difference =>
    -- Both labels must move together or not at all. The second is local.
    require (!dynamic && p.moves k == p.moves (p.link.key a.file (r.less.getD 0)))
      s!"{what ()} cannot refer to {p.label k}, recompile with -fPIC"
    let some j := r.less | throw s!"{what ()} lacks its second label"
    if let .inside f n _ := p.place (p.link.key a.file j) then
      require (!p.link.source.dropped[f]!.contains n) s!"{what ()} refers to a discarded section"
    return []
  | .branch | .branchFromTable => return if dynamic then [own,.call k] else [own]
  | .tableRelative => return [own]
  | .size =>
    require (!(dynamic && p.shared)) s!"{what ()} needs the size of {p.label k} at run time"
    return [own]
  | .templateOffset | .threadOffset =>
    require (!dynamic) s!"{what ()} cannot refer to {p.label k}, recompile with -fPIC"
    require (rule.value == .templateOffset || !p.shared) s!"{what ()} is not allowed in a shared object"
    return [own]
  | .relative | .fromTable | .pageRelative _ | .pageOffset | .pageRest _ =>
    if dynamic then return own :: (← p.fix what k)
    require (!p.options.kind.pic || p.moves k) s!"{what ()} cannot refer to the fixed address of {p.label k}"
    return [own]
  | .address =>
    let field := fun (request : LoaderRequest) (symbol : Option Key) (addend : Amount) =>
      [own,.field ⟨.field atom r.offset,request,symbol,addend⟩]
    if dynamic then
      if rule.pointer p.machine.word && a.data.writes then return field .pointer (some k) (.constant r.addend)
      -- The address of a PLT entry or copy still moves with the image.
      require (!p.options.kind.pic) s!"{what ()} cannot hold the address of {p.label k}, recompile with -fPIC"
      return own :: (← p.fix what k)
    if !p.moves k then return [own]
    require (rule.pointer p.machine.word) s!"{what ()} cannot hold the address of {p.label k}, recompile with -fPIC"
    require a.data.writes s!"{what ()} needs a run-time relocation in read-only storage"
    return field .relative none (.address k r.addend)
  | _ => throw s!"{what ()} is not supported here"

def relocation (atom : Nat) (a : Atom) (r : Reloc) : Result (List Need) := do
  if p.machine.marker r.code then return []
  let file := p.link.source.files[a.file]!
  let some rule := p.machine.rule r.code | throw s!"{file.path}: unsupported relocation type {r.code} in {a.data.name}"
  let k := p.link.key a.file r.symbol
  let what := fun (_ : Unit) => s!"{file.path}: relocation type {r.code} in {a.data.name}"
  require (r.offset+rule.width ≤ a.data.size) s!"{what ()} is outside the section"
  p.checkTarget file what k
  let far := p.behind file a r rule k
  require far.isNone (far.elim "" fun (name,size,off) => s!"{file.path}: {a.data.name} refers to offset {off} of mergeable section {name}, which has only {size} bytes")
  require (p.place k == .missing || rule.value == .size || rule.value.slot == some .module || rule.value.tls == p.threadLocal k)
    s!"{what ()} disagrees about whether {p.label k} is thread-local"
  match rule.value.slot with
  | some s =>
    if let .slotAddress _ := rule.value then
      require (!p.options.kind.pic) s!"{what ()} is not position-independent, recompile with -fPIC"
    return [.resolver k,.slot s k]
  | none => p.direct atom a r rule what k

def scan (options : Options) (link : Linkage) (atoms : Array Atom) : Result Plan := do
  let mut p : Plan := {options, link, atoms}
  -- An indirect function that other modules see is published as its PLT entry.
  for k in exported options link do p := p.addResolver k
  for i in [:atoms.size] do
    let a := atoms[i]!
    for r in a.data.relocs do
      let needs ← p.relocation i a r
      p := needs.foldl add p
  return p

private theorem add_same (p : Plan) (n : Need) :
    (p.add n).options = p.options ∧ (p.add n).link = p.link ∧ (p.add n).atoms = p.atoms := by
  cases n <;> simp only [add,addSlot,addCall,addResolver] <;> repeat' split
  all_goals first | exact ⟨rfl,rfl,rfl⟩ | simp

private theorem adds_same (ns : List Need) (p : Plan) :
    (ns.foldl add p).options = p.options ∧ (ns.foldl add p).link = p.link ∧ (ns.foldl add p).atoms = p.atoms := by
  induction ns generalizing p with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons n ns ih =>
    obtain ⟨a,b,c⟩ := ih (p.add n)
    obtain ⟨d,e,f⟩ := add_same p n
    exact ⟨a.trans d,b.trans e,c.trans f⟩

/-- A plan is about the link and the sections that it was made for. -/
theorem scan_same {o : Options} {l : Linkage} {atoms : Array Atom} {p : Plan} (ok : scan o l atoms = .ok p) :
    p.options = o ∧ p.link = l ∧ p.atoms = atoms := by
  let Same := fun (p : Plan) => p.options = o ∧ p.link = l ∧ p.atoms = atoms
  unfold scan at ok
  obtain ⟨q,first,ok⟩ := CoreLink.bind_ok.mp ok
  obtain ⟨r,second,ok⟩ := CoreLink.bind_ok.mp ok
  cases ok
  have q_ : Same q := by
    refine CoreLink.loop_ok (P := fun _ p => Same p) first ⟨rfl,rfl,rfl⟩ fun _ k _ p s _ h ok => ?_
    cases ok
    obtain ⟨a,b,c⟩ := add_same p (.resolver k)
    exact ⟨_,rfl,a.trans h.1,b.trans h.2.1,c.trans h.2.2⟩
  simp only [Std.Legacy.Range.forIn_eq_forIn_range'] at second
  refine CoreLink.loop_ok (P := fun _ p => Same p) second q_ fun _ i _ p s _ h ok => ?_
  obtain ⟨t,inner,ok⟩ := CoreLink.bind_ok.mp ok
  cases ok
  refine ⟨_,rfl,?_⟩
  rw [← Array.forIn_toList] at inner
  refine CoreLink.loop_ok (P := fun _ p => Same p) inner h fun _ r _ p s _ h ok => ?_
  obtain ⟨ns,_,ok⟩ := CoreLink.bind_ok.mp ok
  cases ok
  obtain ⟨a,b,c⟩ := adds_same ns p
  exact ⟨_,rfl,a.trans h.1,b.trans h.2.1,c.trans h.2.2⟩

/-- The words that the linker stores in a GOT entry, and the
relocations which complete it at run time. Thread-local storage of the
executable is always module one. -/
def entry (s : Slot) (k : Key) (word : Nat) : List Amount × List Action :=
  let act := fun (i : Nat) (r : LoaderRequest) (symbol : Option Key) (a : Amount) => Action.mk (.table (word+i)) r symbol a
  let dynamic := p.dynamic k
  match s with
  | .address =>
    if dynamic then ([.zero],[act 0 .slot (some k) .zero])
    else if p.moves k then ([.address k 0],[act 0 .relative none (.address k 0)])
    else ([.address k 0],[])
  | .threadOffset =>
    if dynamic then ([.zero],[act 0 .thread (some k) .zero])
    else if p.shared then ([.zero],[act 0 .thread none (.template k)])
    else ([.thread k],[])
  | .general =>
    if dynamic then ([.zero,.zero],[act 0 .module (some k) .zero,act 1 .block (some k) .zero])
    else if p.shared then ([.zero,.block k],[act 0 .module none .zero])
    else ([.constant 1,.block k],[])
  | .module => if p.shared then ([.zero,.zero],[act 0 .module none .zero]) else ([.constant 1,.zero],[])
  | .descriptor =>
    if dynamic then ([.zero,.zero],[act 0 .descriptor (some k) .zero])
    else ([.zero,.zero],[act 0 .descriptor none (.template k)])

/-- Fill the slots of indirect functions. -/
def resolutions : Array Action :=
  p.resolvers.mapIdx fun i k => ⟨.jump (p.calls.size+i),.indirect,none,.resolver k⟩

/-- Whether these follow the PLT relocations. With lazy binding, some
loaders do not expect them there. -/
def lateResolvers : Bool := ![.power,.loongarch,.arm,.sh,.sparc,.ppc32].contains p.machine || p.options.static

/-- Everything in the main relocation table: relative ones first, and those that can run a resolver last. -/
def actions : Array Action :=
  let table := p.slots.flatMap fun (s,k,n) => (p.entry s k n).2.toArray
  let copies := p.copies.mapIdx fun i c => Action.mk (.copy i) .copy (some c.key) .zero
  let all := p.fields ++ table ++ copies
  let calls := p.calls.mapIdx fun i k =>
    if p.distant k then Action.mk (.jump i) .jump (some k) (.entry i)
    else ⟨.jump i,if p.machine.distant then .slot else .jump,some k,.zero⟩
  let all := if p.machine.eager then all ++ calls else all
  -- A resolver can read data that the loader has to fill first.
  let resolves := fun (a : Action) => a.symbol.any fun k => p.kind k == 10
  all.filter (·.request == .relative) ++ all.filter (fun a => a.request != .relative && !resolves a) ++ all.filter resolves ++
    if p.lateResolvers then #[] else p.resolutions

/-- The PLT relocations follow the entries. Indirect functions come
last, so a resolver runs when everything else is in place. -/
def jumps : Array Action :=
  (if p.machine.eager then #[] else p.calls.mapIdx fun i k => ⟨.jump i,.jump,some k,.zero⟩) ++
    if p.lateResolvers then p.resolutions else #[]

end Plan

end SystemLink
