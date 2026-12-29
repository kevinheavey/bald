import CoreLinkPatch
import WasmLinkMeaningCheck
import WasmLinkReadModule
import WasmLinkWrite
import WasmLinkTablesCustom

/-! Custom sections. Those of the inputs with one name are joined, which is
how debug information arrives. `Joined` says what that means in terms of the finished
file, so that a debugger finds each function and variable where it is. The
linker writes the others itself: names, tools, features and the build ID. -/
namespace WasmLink.Meaning
open CoreLink Tables

/-- Sections that a linker reads rather than copies. -/
def consumed (name : String) : Bool :=
  ["linking", "name", "producers", "target_features", "dylink.0", ".llvmbc", ".llvmcmd"].contains name ||
    name.startsWith "reloc."

/-- One input's part of a joined section. -/
structure Part where
  file : Nat
  /-- The position in that file's `Module.customs`. -/
  custom : Nat
  /-- Where it starts in the joined section. -/
  start : Nat
  deriving Repr, Inhabited

structure Join where
  name : String
  parts : Array Part
  deriving Repr, Inhabited

def Link.custom? (l : Link) (f c : Nat) : Option (Custom × List Fixup) := do
  let o ← l.files[f]?
  return (← o.module.customs[c]?, (← o.custom[c]?).toList)

/-- Where the next part of a section goes, after `size` bytes. The parts are next to each other, except that a reader of coverage data
expects each file's records at a multiple of 8. -/
def partStart (name : String) (size : Nat) : Nat := if name = "__llvm_covfun" then (size+7)/8*8 else size

/-- The parts of a section so far, and its size. -/
abbrev Joining := Array Part × Nat

/-- Put custom section `i` of file `f`, which has `size` bytes, after the parts of section `name` that are there. -/
def Joining.add (name : String) (j : Joining) (f i size : Nat) : Joining :=
  (j.1.push ⟨f, i, partStart name j.2⟩, partStart name j.2+size)

/-- The custom sections of the inputs that go into the output: file, position there, name and size. -/
def Link.contributions (l : Link) (strip : Strip) : List (Nat × Nat × String × Nat) :=
  l.listed.flatMap fun f => ((l.files[f]?.map (·.module.customs)).getD #[]).toList.zipIdx.filterMap fun (c, i) =>
    if consumed c.name ∨ (strip ≠ .nothing ∧ c.name.startsWith ".debug_") ∨ !l.keeps f (.custom i) then none else some (f, i, c.name, c.data.size)

/-- The names of joined sections, in the order in which they come first, and their parts. -/
def gatherJoin : Array String × Std.HashMap String Joining → Nat × Nat × String × Nat → Array String × Std.HashMap String Joining
  | (names, found), (f, i, name, size) =>
    (if found.contains name then names else names.push name, found.insert name ((found.getD name (#[], 0)).add name f i size))

/-- The input sections to join, by name. -/
def Link.joins (l : Link) (strip : Strip) : Array Join :=
  let (names, found) := (l.contributions strip).foldl gatherJoin (#[], {})
  names.map fun n => ⟨n, (found.getD n (#[], 0)).1⟩

/-- Where each part of the joined sections starts, by its file and its position there. -/
def partStarts (joins : Array Join) : Std.HashMap (Nat × Nat) Nat :=
  joins.foldl (fun m j => j.parts.foldl (fun m x => m.insert (x.file, x.custom) x.start) m) {}

/-- Where the pieces of the finished file are. -/
structure Positions where
  /-- The functions that the output imports, which come first in the index space. -/
  imported : Nat
  /-- The start of each body in the contents of the code section. -/
  bodies : Array Nat
  /-- `partStarts` of the joined sections. -/
  parts : Std.HashMap (Nat × Nat) Nat

/-- Whether symbol `s`, which means `t`, is a thread-local variable. -/
def Thing.isThreadLocal (t : Thing) (s : Symbol) : Bool := (t matches .data ..) && s.flags &&& 0x100 ≠ 0

/-- What a field of a custom section stands for. A thing without a number is
not in the output. -/
def Positions.request (p : Positions) (l : Link) (im : Image) (f : Nat) (section_ : String) (fx : Fixup) :
    Result Request := do
  let q : Request := {
    kind := fx.kind, target := none, addend := fx.addend, custom := some section_
    shared := l.options.shared, movable := l.options.movable}
  let .symbol i := fx.target | throw "a custom section names a type"
  let s ← must (l.symbol? (f, i)) "no such symbol"
  let q := {q with target := some s.kind}
  let gone := {q with found := .dropped}
  if s.kind = .section_ then
    let .custom c := s.definition | throw "a section symbol without a section"
    return match p.parts[(f, c)]? with
      | some start => {q with meaning.position := start}
      | none => gone
  match l.referent f i with
  | .ok (.number a) => return {q with meaning.address := a}
  | .ok (.thing t offset) =>
    match im.at t with
    | none => return gone
    | some n =>
    if s.kind = .data then
      -- Nobody knows the address of another module's variable yet.
      return if t.isLoaderAddress then {q with addend := 0} else {q with
        meaning.address := n+offset, meaning.threadBase := im.threadBase
        threadLocal := t.isThreadLocal s}
    else if (rule fx.kind).any (·.value = .position) then
      return match if n < p.imported then none else p.bodies[n-p.imported]? with
        | some at_ => {q with meaning.position := at_}
        | none => gone
    else
      -- A mention gives no function a table entry, but it may have one.
      return {q with meaning.index := n, meaning.slot := (im.at (.slot t)).getD 0, meaning.tableBase := im.tableBase}
  -- Dead code may mention what nothing defines.
  | _ => return gone

/-! ## Writing -/

def putJoin (p : Positions) (l : Link) (im : Image) (j : Join) : Result Custom := do
  let mut out := ByteArray.empty
  for x in j.parts do
    let (c, fixups) ← must (l.custom? x.file x.custom) "no such section"
    let fields ← fixups.mapM fun fx => label s!"{(l.files[x.file]!).path}, {c.name}+{fx.offset}" do
      return (fx.offset, ⟨(← (← p.request l im x.file j.name fx).fill).toArray⟩)
    out := out ++ ⟨Array.replicate (x.start-out.size) 0⟩ ++ (← Patch.puts c.data fields)
  return ⟨j.name, out⟩

/-- Where each body will start, after the number of functions and the sizes. -/
def bodyStarts (bodies : Array ByteArray) : Array Nat :=
  (bodies.foldl (fun (at_, out) b =>
    let start := at_+(putUnsigned b.size).size
    (start+b.size, out.push start)) ((putUnsigned bodies.size).size, #[])).2

/-! ## What joined sections mean -/

def spans (fixups : List Fixup) : List (Nat × Nat) :=
  fixups.map fun fx => (fx.offset, ((rule fx.kind).map (·.field.width)).getD 0)

/-- A field that asks for the index of a function that is missing, or declared with the wrong type, may hold that of the one that traps
in its place. The linker may have made that for a call. Its address is null. -/
def Link.StandsIn (l : Link) (out : Module) (f : Nat) (fx : Fixup) (q : Request) (bytes : List UInt8) : Prop :=
  ∃ i type n, fx.target = .symbol i ∧ l.callee f i = .ok (.trap type) ∧
    ((rule fx.kind).any (·.value = .slot) = true ∨ (rule fx.kind).any (·.value = .index) = true ∧ Traps out n type) ∧
    {q with found := .defined, meaning := {index := n}}.check bytes = true

/-- `data` holds an input section from `x.start` on. Outside its fields the bytes
are the same. Each field holds what the formula of its type
gives for the place where its target ended up. -/
def Joined (p : Positions) (l : Link) (im : Image) (out : Module) (name : String) (data : ByteArray) (x : Part) : Prop :=
  ∃ c fixups, l.custom? x.file x.custom = some (c, fixups) ∧ c.name = name ∧
    let here := data.extract x.start (x.start+c.data.size)
    here.size = c.data.size ∧ Patch.wipe here (spans fixups) = Patch.wipe c.data (spans fixups) ∧
    ∀ fx ∈ fixups, ∃ q, p.request l im x.file name fx = .ok q ∧ ∃ width, (fx.offset, width) ∈ spans fixups ∧
      let bytes := (here.extract fx.offset (fx.offset+width)).toList
      q.check bytes = true ∨ l.StandsIn out x.file fx q bytes

def Link.checkStandsIn (l : Link) (out : Module) (f : Nat) (fx : Fixup) (q : Request) (bytes : List UInt8) : Result Unit := do
  let .symbol i := fx.target | throw "a custom section names a type"
  let .trap type ← l.callee f i | throw "its target is not missing"
  let r ← must (rule fx.kind) "unknown type"
  let n := ((r.field.read bytes).getD 0).toNat
  let good := require ({q with found := .defined, meaning := {index := n}}.check bytes) "wrong index"
  match r.value with
  | .slot => good
  | .index => checkTrap out n type *> good
  | _ => throw "nothing stands in for this"

theorem Link.checkStandsIn_sound {l : Link} {out f fx q bytes} (h : l.checkStandsIn out f fx q bytes = .ok ()) : l.StandsIn out f fx q bytes := by
  unfold checkStandsIn at h
  split at h
  · rename_i i target
    obtain ⟨c, hc, h⟩ := bind_ok.mp h
    split at h
    · obtain ⟨r, hr, h⟩ := bind_ok.mp h
      dsimp only at h
      refine ⟨i, _, ((r.field.read bytes).getD 0).toNat, target, hc, ?_⟩
      rw [must_ok hr]
      split at h
      · rename_i slot; exact ⟨.inl (by simp [slot]), require_ok.mp h⟩
      · rename_i index
        obtain ⟨_, ht, h⟩ := bind_ok.mp h
        exact ⟨.inr ⟨by simp [index], checkTrap_sound ht⟩, require_ok.mp h⟩
      · cases h
    · cases h
  · cases h

def checkPart (p : Positions) (l : Link) (im : Image) (out : Module) (name : String) (data : ByteArray) (x : Part) : Result Unit := do
  let (c, fixups) ← must (l.custom? x.file x.custom) "no such section"
  require (c.name = name) "a part of another section"
  let here := data.extract x.start (x.start+c.data.size)
  require (here.size = c.data.size) "truncated"
  require (Patch.wipe here (spans fixups) = Patch.wipe c.data (spans fixups)) "changed outside fields"
  checkAll (fun fx => do
    let q ← p.request l im x.file name fx
    let width := ((rule fx.kind).map (·.field.width)).getD 0
    let bytes := (here.extract fx.offset (fx.offset+width)).toList
    if q.check bytes then return else
      require (l.checkStandsIn out x.file fx q bytes).toBool s!"wrong field at {fx.offset}") fixups

theorem checkPart_sound {p l im out name data x} (h : checkPart p l im out name data x = .ok ()) :
    Joined p l im out name data x := by
  obtain ⟨⟨c, fixups⟩, hc, h⟩ := bind_ok.mp h
  obtain ⟨_, hn, h⟩ := bind_ok.mp h
  obtain ⟨_, hs, h⟩ := bind_ok.mp h
  obtain ⟨_, hw, h⟩ := bind_ok.mp h
  refine ⟨c, fixups, must_ok hc, require_iff hn, require_iff hs, require_iff hw, fun fx mem => ?_⟩
  obtain ⟨q, hq, h⟩ := bind_ok.mp (checkAll_sound h fx mem)
  refine ⟨q, hq, _, List.mem_map.mpr ⟨fx, mem, rfl⟩, ?_⟩
  dsimp only at h
  split at h
  · rename_i ok; exact .inl ok
  · have := require_ok.mp h
    refine .inr (Link.checkStandsIn_sound ?_)
    generalize l.checkStandsIn .. = r at this
    cases r with
    | ok => rfl
    | error => cases this

/-! ## Sections of the linker's own -/

/-- The tools and languages of all inputs. -/
def Link.producers (l : Link) : Result (List (String × List (String × String))) := do
  let mut out : List (String × List (String × String)) := []
  for f in l.listed do
    let o ← must l.files[f]? "no such file"
    for (field, tools) in (← label o.path (Tables.producers.among "producers" o.module.customs)).getD [] do
      let known := (out.lookup field).getD []
      let known := tools.foldl (fun known t => if known.any (·.1 == t.1) then known else known ++ [t]) known
      out := if out.any (·.1 == field) then out.map fun p => if p.1 == field then (field, known) else p
        else out ++ [(field, known)]
  return out

/-- Names for debuggers and stack traces. -/
def Writer.names (w : Writer) (groups : Array String) : Names := Id.run do
  let l := w.link
  let mut known : Std.HashMap Thing String := {}
  for (o, f) in l.files.toList.zipIdx do
    for s in o.symbols do
      let t? := match s.kind, s.definition with
        | .func, .index n => some (Thing.func f n)
        | .global, .index n => some (Thing.global f n)
        | .table, .index n => some (Thing.table f n)
        | .tag, .index n => some (Thing.tag f n)
        | _, .undefined => s.import_.bind fun i => o.module.imports[i]?.bind fun i =>
            (shape? o.module i.item).map (Thing.outside i.module i.name ·)
        | _, _ => none
      if let some t := t? then known := known.insertIfNew t s.name
  let name (t : Thing) := match t with
    | .made n => n
    | .outside _ n _ => known.getD t n
    | .command t => (known.getD t "") ++ ".command_export"
    | t => known.getD t ""
  let of (space : Space) := (w.imports.filter fun
      | .outside _ _ shape => shape.space == space
      | _ => false).map name
  let map (items : Array String) : NameMap := (items.zipIdx.map fun (n, i) => (i, n)).filter (·.2 != "")
  let own := if w.settings.importTable then #[tableName] else #[]
  return {
    module := some (w.settings.soname.getD (named (w.settings.output.splitOn "/").getLast!))
    functions := map (of .func ++ w.functions.map fun
      | .thing t => name t
      | .trap _ => "undefined_stub"
      | .start => "__wasm_apply_global_relocs"
      | .relocator => relocator)
    globals := map (of .global ++ w.globals.map name)
    tables := map (own ++ of .table ++ (if w.hasTable ∧ !w.settings.importTable then #[tableName] else #[]) ++ w.tables.map name)
    tags := map (of .tag ++ w.tags.map name)
    data := map groups }

/-- Two FNV-1a hashes with different starts. A build ID only has to tell files apart. -/
def fingerprint (b : ByteArray) : List UInt8 :=
  let hash (seed : UInt64) := b.foldl (fun h c => (h ^^^ c.toUInt64)*0x100000001b3) seed
  let bytes (h : UInt64) := (List.range 8).map fun i => (h >>> (8*i).toUInt64).toUInt8
  bytes (hash 0xcbf29ce484222325) ++ bytes (hash 0x84222325cbf29ce4)

/-- The `build_id` section, if there is to be one, for a file that is otherwise finished. -/
def _root_.WasmLink.Settings.buildIdSection (s : Settings) (file : Result ByteArray) : Result (Array Custom) := do
  match s.buildId with
  | none => return #[]
  | some (.bytes b) => return #[⟨"build_id", Codec.blob.put ⟨b.toArray⟩⟩]
  | some .hash => return #[⟨"build_id", Codec.blob.put ⟨(fingerprint (← file)).toArray⟩⟩]

/-- What the module says to a loader. A weak import may be missing. Exported thread-locals are offsets in their block. -/
def Writer.dylink (w : Writer) : Dylink :=
  let l := w.link
  let weak := (w.imports.toList.filterMap fun
    | .outside module name shape =>
      if (module = "env" ∨ (Thing.outside module name shape).isLoaderAddress) ∧ l.optional name then some name else none
    | _ => none).eraseDups
  let movable := l.options.movable
  let common (o : Offered) := match o.what with
    | .thing t _ => l.threadLocal t
    | _ => false
  { memorySize := if movable then (w.flag.map (·+4)).getD ((w.groups.back?.map (·.stop)).getD 0) else 0
    memoryAlign := if !movable then 0 else w.groups.foldl (fun a g => g.parts.foldl (fun a (f, s, _) =>
      max a (((l.segment? f s).map (·.1.align)).getD 0)) a) (if w.flag.isSome then 2 else 0)
    tableSize := if movable then w.slots.size else 0
    tableAlign := 0
    needed := l.needed
    exports := w.offers.filterMap fun o => if common o then some (o.name, threadLocalExport) else none
    imports := weak.map fun n => ("env", n, 0x11)
    runpaths := w.settings.runpaths }

/-- All custom sections, in wasm-ld's order. -/
def Writer.customs (w : Writer) (m : Module) (groups : Array String) (joins : Array Join) : Result (Array Custom) := do
  let l := w.link
  let s := w.settings
  let bodies := bodyStarts (m.functions.map (·.body))
  let positions : Positions := ⟨(importsOf m isFunc).size, bodies, partStarts joins⟩
  let mut out := #[]
  if l.loads then out := out.push (← Tables.dylink.custom "dylink.0" w.dylink)
  out := out ++ (← joins.mapM (putJoin positions l w.image))
  let wanted (name : String) (stripped : Bool) := !stripped || s.keepSections.contains name
  if wanted "name" (s.strip != .nothing) then out := out.push (← Tables.names.custom "name" (w.names groups))
  let tools ← l.producers
  if !tools.isEmpty ∧ wanted "producers" (s.strip == .all) then out := out.push (← producers.custom "producers" tools)
  let (features, _) := l.features s
  if !features.isEmpty ∧ wanted "target_features" (s.strip == .all) then
    out := out.push (← targetFeatures.custom "target_features" (features.map ('+', ·)))
  return out ++ (← s.buildIdSection (encode {m with customs := out}))

end WasmLink.Meaning
