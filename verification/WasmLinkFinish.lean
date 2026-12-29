import WasmLinkCustoms
import WasmLinkMeaningProofs
import WasmLinkValidFile

/-! Link: resolve names, find what is needed, place it,
write it, then read the finished bytes and check them. `link_sound` says
what every successful link has passed. -/
namespace WasmLink.Meaning
open CoreLink

/-! ## What starting the module needs -/

/-- The entries that a table has when the module starts, or that a loader reserves in its one. -/
def tableSize (m : Module) (t : Nat) : Nat :=
  if isMovable m ∧ t = 0 then ((dylink? m).map (·.tableSize)).getD 0 else
  match ((m.imports.toList.filterMap fun i => match i.item with
      | .table t => some t
      | _ => none) ++ m.tables.toList)[t]? with
  | some t => t.limits.min
  | none => 0

/-- A segment that is copied when the module starts, to a place that exists. -/
def Lands (m : Module) (room : Nat → Nat) (size : Nat) (p : Placement) : Prop :=
  ∃ i e a, p = .active i e ∧ origin? m e = some a ∧ a+size ≤ room i

/-- A segment that does nothing when the module starts. Only code uses it, or it says which functions code may refer to. -/
def Idle (e : Element) : Prop := ∀ t o, e.placement ≠ .active t o

/-- What the fields of a placed thing lead to. -/
def Link.uses (l : Link) (im : Image) (t : Thing) : List Thing :=
  let through (f : Nat) (fixups : List Fixup) := fixups.filterMap fun fx =>
    (l.claim im f (some 0) fx).toOption.bind Claim.thing?
  match t with
  | .func f i => ((l.files[f]?.bind fun o => defined? o.module isFunc o.code i).map fun x => through f x.toList).getD []
  | .data f s _ => ((l.segment? f s).map fun (_, _, x) => through f x).getD []
  | .slot t => [t]
  | _ => []

/-- What a row can mean, called or not. -/
def Link.senses (l : Link) (r : Row) : List Thing :=
  [l.callee r.1 r.2, l.referent r.1 r.2, l.address r.1 r.2].filterMap fun
    | .ok (.thing t _) => some t
    | _ => none

/-- An import that something in the module uses. Without garbage collection, any input may have used it. -/
def Link.Imports (l : Link) (im : Image) (t : Thing) : Prop :=
  (∃ u, (im.at u).isSome = true ∧ t ∈ l.uses im u) ∨
  (l.options.gc = false ∧ ∃ r ∈ l.rows, t ∈ l.senses r) ∨
  -- As wasm-ld does, a module can also import a function by its name if a loader supplies its address.
  (∃ u name type, (im.at u).isSome = true ∧ l.options.loaderAddress .func name ∈ l.uses im u ∧ t = .outside "env" name (.func type)) ∨
  -- And its own weak function, which it also exports.
  (∃ name type, (l.replaceable name).any Symbol.weak = true ∧ t = .outside "env" name (.func type)) ∨
  -- A module that a loader places can import these without a use.
  (l.options.movable = true ∧ ∃ name ∈ loaderGlobals, t = .outside "env" name (.global (l.options.pointer (name = "__stack_pointer"))))

/-- An import that the command line or an input asked for. -/
def Wanted (s : Settings) (l : Link) (out : Module) (im : Image) (i : Import) : Prop :=
  (isMemory i.item = true ∧ s.importMemory = some (i.module, i.name)) ∨
  (isTable i.item = true ∧ (s.importTable = true ∨ s.options.movable = true) ∧ i.module = "env" ∧ i.name = tableName) ∨
  ∃ shape, l.Imports im (.outside i.module i.name shape) ∧ shape? out i.item = some shape

/-- The bytes of memory that the module asks for. -/
def leastMemory (m : Module) : Nat := ((memory? m).map fun l => l.min*2^(l.page.getD 16)).getD 0

/-- Whether an export is a thread-local. -/
def Link.sharesOut (l : Link) (name : String) : Bool :=
  (l.exported name).any fun | .thing t _ => l.threadLocal t | _ => false

/-- What a loader has to know. It would refuse to load a module if it did not know
that an import may be missing. An exported address counts from the start of the module's memory, but that
of a thread-local from its thread's block. -/
def Link.Described (l : Link) (s : Settings) (out : Module) : Prop :=
  ∃ d, dylink? out = some d ∧ d.needed.eraseDups = l.needed.eraseDups ∧ d.runpaths = s.runpaths ∧
    (∀ i ∈ out.imports, (i.module = "env" ∨ i.module = "GOT.mem" ∨ i.module = "GOT.func") → l.optional i.name = true →
      ∃ x ∈ d.imports, x.1 = "env" ∧ x.2.1 = i.name ∧ x.2.2 &&& 3 = 1) ∧
    ∀ e ∈ out.exports, e.space = .global → (l.sharesOut e.name = true ↔ ∃ x ∈ d.exports, x.1 = e.name ∧ x.2 &&& threadLocalExport ≠ 0)

/-- The engine can start the module, and its memory is as the options say. -/
structure Starts (s : Settings) (l : Link) (out : Module) (im : Image) : Prop where
  /-- `Begins` covers what code copies. -/
  data : ∀ d ∈ out.data, d.placement = .passive ∨ Lands out (fun _ => memorySize out) d.bytes.size d.placement
  elements : ∀ e ∈ out.elements, Idle e ∨ Lands out (tableSize out) e.items.size e.placement
  /-- An engine refuses to start a module if one import is missing. -/
  imports : ∀ i ∈ out.imports, Wanted s l out im i
  initial : ∀ n, s.initialMemory = some n → leastMemory out = n
  heap : ∀ n, s.initialHeap = n → ∀ t ∈ im.stackTop.toList, t+n ≤ leastMemory out
  /-- Only a loader can give a module a stack. -/
  stack : s.options.movable = false → im.stackTop.isSome = true ∧ s.options.stackSize ≤ leastMemory out
  size : memorySize out ≤ leastMemory out
  limit : (memory? out).map (·.max) = some (match s.maxMemory with
    | some n => some (n/pageSize)
    | none => s.usualLimit (leastMemory out/pageSize))
  imported : ∀ p, s.importMemory = some p → ∃ i ∈ out.imports, isMemory i.item = true ∧ (i.module, i.name) = p
  table : s.exportTable = true → ∃ e ∈ out.exports, e.name = tableName ∧ e.space = .table
  described : l.loads = true → l.Described s out

def lands (m : Module) (room : Nat → Nat) (size : Nat) : Placement → Bool
  | .active i e => (origin? m e).any fun a => a+size ≤ room i
  | _ => false

def passive : Placement → Bool | .passive => true | _ => false

theorem passive_sound {p} (h : passive p = true) : p = .passive := by cases p <;> first | rfl | cases h

def idle : Placement → Bool | .active .. => false | _ => true

theorem idle_sound {e : Element} (h : idle e.placement = true) : Idle e := by
  intro t o is
  rw [is] at h
  cases h

theorem lands_sound {m room size p} (h : lands m room size p = true) : Lands m room size p := by
  cases p with
  | active i e =>
    obtain ⟨a, ha, h⟩ := (Option.any_eq_true _ _).mp h
    exact ⟨i, e, a, rfl, ha, of_decide_eq_true h⟩
  | _ => cases h

/-- All that the placed things use. -/
def Link.usedBy (l : Link) (im : Image) : Std.HashSet Thing :=
  Std.HashSet.ofList (im.place.toList.flatMap fun (u, _) => l.uses im u)

theorem Link.usedBy_sound {l : Link} {im t} (h : (l.usedBy im).contains t = true) :
    ∃ u, (im.at u).isSome = true ∧ t ∈ l.uses im u := by
  simp only [usedBy, Std.HashSet.contains_ofList, List.contains_iff_mem, List.mem_flatMap] at h
  obtain ⟨⟨u, n⟩, hu, h⟩ := h
  exact ⟨u, by simp [Image.at, Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hu], h⟩

/-- Whether `Link.Imports` allows `t`. `used` is `Link.usedBy`, and `senses` has those of all rows if they count. -/
def Link.imported (l : Link) (used senses : Std.HashSet Thing) (t : Thing) : Bool :=
  used.contains t || (!l.options.gc && senses.contains t) ||
  (match t with
    | .outside "env" name (.func _) => used.contains (l.options.loaderAddress .func name) || (l.replaceable name).any Symbol.weak
    | _ => false) ||
  (l.options.movable && loaderGlobals.any fun name =>
    t = .outside "env" name (.global (l.options.pointer (name = "__stack_pointer"))))

def Link.allSenses (l : Link) : Std.HashSet Thing :=
  if l.options.gc then {} else Std.HashSet.ofList (l.rows.flatMap l.senses)

theorem Link.imported_sound {l : Link} {im t} (h : l.imported (l.usedBy im) l.allSenses t = true) : l.Imports im t := by
  simp only [imported, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true, decide_eq_true_eq] at h
  rcases h with ((h | ⟨g, h⟩) | h) | ⟨g, name, hn, h⟩
  · exact Or.inl (usedBy_sound h)
  · simp only [allSenses, g, Bool.false_eq_true, ite_false, Std.HashSet.contains_ofList, List.contains_iff_mem,
      List.mem_flatMap] at h
    exact Or.inr (.inl ⟨g, h⟩)
  · split at h
    · rename_i name type
      rcases (Bool.or_eq_true ..).mp h with h | h
      · obtain ⟨u, hu, h⟩ := usedBy_sound h
        exact Or.inr (.inr (.inl ⟨u, name, type, hu, h, rfl⟩))
      · exact Or.inr (.inr (.inr (.inl ⟨name, type, h, rfl⟩)))
    · cases h
  · exact Or.inr (.inr (.inr (.inr ⟨g, name, hn, h⟩)))

def wanted (s : Settings) (allowed : Thing → Bool) (out : Module) (i : Import) : Bool :=
  (isMemory i.item && s.importMemory == some (i.module, i.name)) ||
  (isTable i.item && (s.importTable || s.options.movable) && i.module == "env" && i.name == tableName) ||
  (shape? out i.item).any fun shape => allowed (.outside i.module i.name shape)

theorem wanted_sound {s l out im i} (h : wanted s (Link.imported l (l.usedBy im) l.allSenses) out i = true) :
    Wanted s l out im i := by
  simp only [wanted, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Option.any_eq_true] at h
  rcases h with (⟨h, k⟩ | ⟨⟨⟨h, k⟩, m⟩, n⟩) | ⟨shape, h, k⟩
  · exact .inl ⟨h, k⟩
  · exact .inr (.inl ⟨h, k, m, n⟩)
  · exact .inr (.inr ⟨shape, Link.imported_sound k, h⟩)

def Link.checkDescribed (l : Link) (s : Settings) (out : Module) : Result Unit := do
  let d ← must (dylink? out) "no facts for a loader"
  require (d.needed.eraseDups = l.needed.eraseDups) "wrong libraries"
  require (d.runpaths = s.runpaths) "wrong run paths"
  checkAll (fun i => require ((i.module = "env" ∨ i.module = "GOT.mem" ∨ i.module = "GOT.func") → l.optional i.name = true →
      d.imports.any (fun x => x.1 = "env" ∧ x.2.1 = i.name ∧ x.2.2 &&& 3 = 1) = true)
    s!"{i.name} is not known to be weak") out.imports.toList
  checkAll (fun e => require (e.space = .global → l.sharesOut e.name = d.exports.any fun x => x.1 = e.name ∧ x.2 &&& threadLocalExport ≠ 0)
    s!"the loader has the wrong idea of whether {e.name} is thread-local") out.exports.toList

theorem Link.checkDescribed_sound {l : Link} {s out} (h : l.checkDescribed s out = .ok ()) : l.Described s out := by
  obtain ⟨d, hd, h⟩ := bind_ok.mp h
  obtain ⟨_, h1, h⟩ := bind_ok.mp h
  obtain ⟨_, h2, h⟩ := bind_ok.mp h
  obtain ⟨_, h3, h⟩ := bind_ok.mp h
  refine ⟨d, must_ok hd, require_iff h1, require_iff h2, fun i hi hm ho => ?_, fun e he hs => ?_⟩
  · obtain ⟨x, hx, h⟩ := List.any_eq_true.mp (require_iff (checkAll_sound h3 i (Array.mem_toList_iff.mpr hi)) hm ho)
    exact ⟨x, hx, by simpa using h⟩
  · rw [require_iff (checkAll_sound h e (Array.mem_toList_iff.mpr he)) hs]
    simp

def checkStarts (s : Settings) (l : Link) (out : Module) (im : Image) : Result Unit := do
  require (out.data.all fun d => passive d.placement || lands out (fun _ => memorySize out) d.bytes.size d.placement) "data outside memory"
  require (out.elements.all fun e => idle e.placement || lands out (tableSize out) e.items.size e.placement) "functions outside the table"
  let used := l.usedBy im
  let senses := l.allSenses
  checkAll (fun i => require (wanted s (l.imported used senses) out i) s!"unexpected import {i.module}.{i.name}") out.imports.toList
  require (s.initialMemory.all (leastMemory out = ·)) "wrong size of memory"
  require (im.stackTop.toList.all fun t => t+s.initialHeap ≤ leastMemory out) "no room for the heap"
  require (s.options.movable = false → im.stackTop.isSome = true ∧ s.options.stackSize ≤ leastMemory out) "no stack"
  require (memorySize out ≤ leastMemory out) "less memory than data"
  require ((memory? out).map (·.max) = some (match s.maxMemory with
    | some n => some (n/pageSize)
    | none => s.usualLimit (leastMemory out/pageSize))) "wrong limit of memory"
  require (s.importMemory.all fun p => out.imports.toList.any fun i => isMemory i.item && (i.module, i.name) == p)
    "memory is not imported"
  require (!s.exportTable || out.exports.toList.any fun e => e.name == tableName && e.space == .table) "the table is not exported"
  if l.loads then l.checkDescribed s out

theorem checkStarts_sound {s l out im} (h : checkStarts s l out im = .ok ()) : Starts s l out im := by
  obtain ⟨_, h1, h⟩ := bind_ok.mp h
  obtain ⟨_, h2, h⟩ := bind_ok.mp h
  obtain ⟨_, h3, h⟩ := bind_ok.mp h
  obtain ⟨_, h4, h⟩ := bind_ok.mp h
  obtain ⟨_, h5, h⟩ := bind_ok.mp h
  obtain ⟨_, h9, h⟩ := bind_ok.mp h
  obtain ⟨_, h10, h⟩ := bind_ok.mp h
  obtain ⟨_, h6, h⟩ := bind_ok.mp h
  obtain ⟨_, h7, h⟩ := bind_ok.mp h
  obtain ⟨_, h8, h11⟩ := bind_ok.mp h
  have h1 := require_ok.mp h1
  have h2 := require_ok.mp h2
  have h4 := require_ok.mp h4
  have h5 := require_ok.mp h5
  have h7 := require_ok.mp h7
  have h8 := require_ok.mp h8
  rw [Array.all_eq_true_iff_forall_mem] at h1 h2
  constructor
  · exact fun d hd => ((Bool.or_eq_true ..).mp (h1 d hd)).imp passive_sound lands_sound
  · exact fun e he => ((Bool.or_eq_true ..).mp (h2 e he)).imp idle_sound lands_sound
  · exact fun i hi => wanted_sound (require_ok.mp (checkAll_sound h3 i (Array.mem_toList_iff.mpr hi)))
  · intro n hn
    simpa [hn] using h4
  · intro n hn t ht
    subst hn
    simpa using List.all_eq_true.mp h5 t ht
  · exact require_iff h9
  · exact require_iff h10
  · exact require_iff h6
  · intro p hp
    simp only [hp, Option.all_some, List.any_eq_true, Array.mem_toList_iff, Bool.and_eq_true, beq_iff_eq] at h7
    exact h7
  · intro ht
    simp only [ht, Bool.not_true, Bool.false_or, List.any_eq_true, Array.mem_toList_iff, Bool.and_eq_true, beq_iff_eq] at h8
    exact h8
  · intro hl
    simp only [hl, ite_true] at h11
    exact Link.checkDescribed_sound h11

/-! ## The finished file -/

/-- `p` has the places of the function bodies and of the joined sections' parts in the file. -/
def Located (b : ByteArray) (m : Module) (joins : Array Join) (p : Positions) : Prop :=
  p.imported = (importsOf m isFunc).size ∧ p.parts = partStarts joins ∧
  ∃ sections, readLayout b = .ok (m, sections) ∧
    (m.functions.size = 0 ∨ ∃ s ∈ sections, s.id = 10 ∧ p.bodies.size = m.functions.size ∧
      ∀ x ∈ p.bodies.toList.zip (m.functions.map (·.body)).toList, Stands s.contents x.2 x.1)

def locate (m : Module) (sections : Array Section) (joins : Array Join) : Result Positions := do
  let imported := (importsOf m isFunc).size
  if m.functions.size = 0 then return ⟨imported, #[], partStarts joins⟩
  match sections.find? (·.id == 10) with
  | none => throw "no code section"
  | some s => return ⟨imported, ← itemStarts (ending Codec.blob.get id) s.contents (m.functions.map (·.body)), partStarts joins⟩

theorem locate_sound {b m sections joins p} (read : readLayout b = .ok (m, sections))
    (h : locate m sections joins = .ok p) : Located b m joins p := by
  unfold locate at h
  split at h
  · rename_i none_
    cases h
    exact ⟨rfl, rfl, sections, read, .inl none_⟩
  split at h
  · cases h
  rename_i s found
  obtain ⟨starts, hs, h⟩ := bind_ok.mp h
  cases h
  obtain ⟨size, stand⟩ := itemStarts_ok hs
  exact ⟨rfl, rfl, sections, read, .inr ⟨s, Array.mem_of_find?_eq_some found,
    by simpa using Array.find?_some found, by simpa using size, stand⟩⟩

/-- What a successful link has written. -/
structure Sound (s : Settings) (l : Link) (b : ByteArray) : Prop where
  /-- An engine accepts the file. -/
  valid : ∃ m, Tables.decode b = .ok m ∧ ∃ c, counted b = .ok c ∧ Valid m c
  /-- It does what the inputs say, and can start. Debug information and
  other joined sections describe it. -/
  preserves : ∃ m im p, Tables.decode b = .ok m ∧ Preserves l m im ∧ Starts s l m im ∧ Located b m (l.joins s.strip) p ∧
    ∀ j ∈ l.joins s.strip, ∃ c ∈ m.customs, c.name = j.name ∧ ∀ x ∈ j.parts, Joined p l im m j.name c.data x

def checkJoin (p : Positions) (l : Link) (im : Image) (m : Module) (j : Join) : Result Unit := label j.name do
  let c ← must (m.customs.find? (·.name == j.name)) "missing section"
  checkAll (checkPart p l im m j.name c.data) j.parts.toList

/-- Check a finished file, given the numbers that it was made with. -/
def verify (s : Settings) (l : Link) (im : Image) (b : ByteArray) : Result Unit := do
  checkFile b
  let (m, sections) ← readLayout b
  check l m im
  checkStarts s l m im
  let p ← locate m sections (l.joins s.strip)
  checkAll (checkJoin p l im m) (l.joins s.strip).toList

theorem verify_sound {s l im b} (h : verify s l im b = .ok ()) : Sound s l b := by
  obtain ⟨_, h1, h⟩ := bind_ok.mp h
  obtain ⟨⟨m, sections⟩, h2, h⟩ := bind_ok.mp h
  obtain ⟨_, h3, h⟩ := bind_ok.mp h
  obtain ⟨_, h4, h⟩ := bind_ok.mp h
  obtain ⟨p, h5, h⟩ := bind_ok.mp h
  refine ⟨checkFile_exact.mp h1, m, im, p, (readLayout_ok h2).1, check_sound h3, checkStarts_sound h4,
    locate_sound h2 h5, fun j hj => ?_⟩
  obtain ⟨c, hc, h⟩ := bind_ok.mp (label_ok (checkAll_sound h j (Array.mem_toList_iff.mpr hj)))
  have hc := must_ok hc
  exact ⟨c, Array.mem_of_find?_eq_some hc, by simpa using Array.find?_some hc,
    fun x hx => checkPart_sound (checkAll_sound h x (Array.mem_toList_iff.mpr hx))⟩

/-! ## The link -/

/-- An undefined name that `--import-undefined` alone does not excuse. That
option is for functions, though a host can supply what an input or a stub
library says that it does. -/
def Link.missing (l : Link) (im : Image) : Option String :=
  im.place.toList.findSome? fun (t, _) =>
    let in_ (f : Nat) (fixups : List Fixup) := fixups.findSome? fun fx => match fx.target with
      | .symbol i => match l.symbol? (f, i), l.referent f i with
        | some s, .ok r =>
          let excused := s.kind = .func ∨ Symbol.weak s ∨ Symbol.explicit s ∨ l.options.dynamic ∨
            l.options.stubs.contains s.name ∨ l.supplied.contains (l.options.means s.name)
          match r with
          | .null | .thing (.outside ..) _ =>
            if excused then none else some s!"{(l.files[f]!).path}: undefined symbol: {s.name}"
          | _ => none
        | _, _ => none
      | _ => none
    match t with
    | .func f i => (l.files[f]?.bind fun o => defined? o.module isFunc o.code i).bind (in_ f ·.toList)
    | .data f s _ => (l.segment? f s).bind fun (_, _, fixups) => in_ f fixups
    | _ => none

/-- What this linker cannot do yet, or the inputs do not allow. -/
def Settings.refuse (s : Settings) (l : Link) : Result Unit := do
  if let some e := l.wrongWidth then throw e
  if s.checkLibraries then for (o, f) in l.files.toList.zipIdx do
    for (sym, i) in o.symbols.toList.zipIdx do
      if let some (.func type) := l.supplied[l.options.means sym.name]? then
        if !Symbol.isLocal sym then if let some t := l.declared f i then
          require (t = type) s!"function signature mismatch: {sym.name}, called in {o.path}"
  let (_, errors) := l.features s
  require errors.isEmpty ("\n".intercalate errors)
  require (!s.compress || s.strip != .nothing || (l.joins s.strip).all fun j => !j.name.startsWith ".debug_")
    "--compress-relocations is incompatible with output debug information. Please pass --strip-debug or --strip-all"

def checkMutable (s : Settings) (l : Link) (m : Module) : Result Unit := do
  if !s.checkFeatures ∨ (l.features s).1.contains "mutable-globals" then return
  for i in m.imports do if let .global ⟨_, true⟩ := i.item then if !i.module.startsWith "GOT." then
    throw s!"mutable global imported but 'mutable-globals' feature not present in inputs: `{i.name}`. Use --no-check-features to suppress."
  for e in m.exports do if e.space = .global then
    if (defined? m isGlobal m.globals e.index).any (·.type.mutable) then
      throw s!"mutable global exported but 'mutable-globals' feature not present in inputs: `{e.name}`. Use --no-check-features to suppress."

/-- The finished file, and warnings. -/
def link (s : Settings) (inputs : List Input) : Result (ByteArray × List String) := do
  require (!s.relocatable) "-r is not supported"
  let l ← resolve s.options inputs
  Settings.refuse s l
  let warnings := l.mismatches
  require (!s.fatalWarnings || warnings.isEmpty) ("\n".intercalate warnings)
  let p ← l.plan s
  if s.options.allowUndefined ∧ !s.ignoreUndefined then if let some e := l.missing p.image then throw e
  let (w, m, groups) ← p.write
  checkMutable s l m
  let customs ← w.customs m groups (l.joins s.strip)
  let b ← Tables.encode {m with customs}
  label "the finished module is wrong" (verify s l p.image b)
  return (b, warnings)

/-- Every file that the linker writes passed its own check, so it is valid
and does what the inputs say. -/
theorem link_sound {s : Settings} {inputs : List Input} {b : ByteArray} {warnings : List String}
    (h : link s inputs = .ok (b, warnings)) : ∃ l, resolve s.options inputs = .ok l ∧ Sound s l b := by
  unfold link at h
  obtain ⟨_, _, h⟩ := bind_ok.mp h
  obtain ⟨l, hl, h⟩ := bind_ok.mp h
  refine ⟨l, hl, ?_⟩
  obtain ⟨_, _, h⟩ := bind_ok.mp h
  obtain ⟨_, _, h⟩ := bind_ok.mp h
  obtain ⟨p, _, h⟩ := bind_ok.mp h
  have finish : ∀ {x : Result (ByteArray × List String)}, x = .ok (b, warnings) →
      (x = do
        let (w, m, groups) ← p.write
        checkMutable s l m
        let customs ← w.customs m groups (l.joins s.strip)
        let b ← Tables.encode {m with customs}
        label "the finished module is wrong" (verify s l p.image b)
        return (b, l.mismatches)) → Sound s l b := by
    intro x hx eq
    rw [eq] at hx
    obtain ⟨⟨w, m, groups⟩, _, h⟩ := bind_ok.mp hx
    obtain ⟨_, _, h⟩ := bind_ok.mp h
    obtain ⟨customs, _, h⟩ := bind_ok.mp h
    obtain ⟨b', _, h⟩ := bind_ok.mp h
    obtain ⟨_, hv, h⟩ := bind_ok.mp h
    simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, _⟩ := h
    exact verify_sound (label_ok hv)
  split at h
  · split at h
    · cases h
    · exact finish h rfl
  · exact finish h rfl

end WasmLink.Meaning
