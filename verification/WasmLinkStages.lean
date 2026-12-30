import WasmLinkClaimProofs
import WasmLinkValidMade

/-! The claim about whole WebAssembly links, cut into what each stage of a linker owes. See clanker-docs/wasm-link-claim.md.

A linker selects files and definitions (`Link`), decides what stays (`Kept`), gives everything a number (`Image`) and writes
the module. The last step has zones that can be proved apart: `Code`, `Data`, `Spaces`, `Exports`, `Startup`, `Limits`,
`Customs` and `Encoded`. `right_iff` says that a module is right exactly if all of them hold, so no stage has to show more
than the claim needs. `join` puts the proofs of the stages together. -/
namespace WasmLink.Meaning
open CoreLink

/-- What stays in a module, and the files whose constructors stay. -/
structure Kept where
  things : Thing → Prop
  live : List Nat

open Classical in
/-- `things`, as a value. -/
noncomputable def Kept.has (k : Kept) (t : Thing) : Bool := decide (k.things t)

/-- **Liveness.** Everything that the kept things need is kept. More can be. -/
structure Keeps (l : Link) (k : Kept) : Prop where
  direct : ∀ f ∈ l.direct, f ∈ k.live
  live : ∀ t f, k.things t → t.file? = some f → f ∈ k.live
  /-- If a field has a meaning, what it leads to stays. The numbers in `im` do not matter for that. `Code` and `Data` owe the meaning. -/
  fields : ∀ t f fixups fx, k.things t → l.fields? t = some (f, fixups) → fx ∈ fixups → (∃ im here c, l.claim im f here fx = .ok c) →
    ∃ im here c, l.claim im f here fx = .ok c ∧ ∀ u, c.thing? = some u → k.things u
  inner : ∀ t, k.things (.slot t) ∨ k.things (.command t) → k.things t
  /-- A required name is that of memory, of a function that a loader calls, or of something that stays. -/
  exports : ∀ name ∈ l.required, name ∈ l.options.memoryNames ∨ name = relocator ∨ l.exported name = [] ∨
    ∃ space, ∃ c ∈ l.exportClaims (l.wrapsCommands k.live k.has) ⟨name, space, 0⟩, ∀ u, c.thing? = some u → k.things u

/-- What the numbers have to say of a name that the linker defines, as far as they can. The last step gives these names their
values, so it can only be right if this holds. -/
def Link.Marks (l : Link) (im : Image) (n : Nat) (name : String) : Prop :=
  let ends := ∀ t a s, im.at t = some a → l.span? t a = some s → s.start+s.size ≤ n
  (name = "__heap_base" → ends ∧ ∀ top, im.stackTop = some top → top ≤ n) ∧ (name = "__data_end" → ends) ∧
  (name = "__global_base" → ∀ t a s, im.at t = some a → l.span? t a = some s → n ≤ s.start) ∧
  (name = "__rodata_start" → ∀ t a s, im.at t = some a → l.readOnly t = true → l.span? t a = some s → n ≤ s.start) ∧
  (name = "__rodata_end" → ∀ t a s, im.at t = some a → l.readOnly t = true → l.span? t a = some s → s.start+s.size ≤ n) ∧
  (name = "__stack_high" → im.stackTop = some n) ∧ (name = "__stack_low" → im.stackTop = some (n+l.options.stackSize)) ∧
  (name = "__indirect_function_table" → n = im.table)

/-- **Numbers.** Each kept thing has one, and none has a number that another needs for itself. -/
structure Numbers (l : Link) (k : Kept) (im : Image) : Prop where
  all : ∀ t, k.things t ↔ (im.at t).isSome = true
  live : im.live = k.live
  distinct : ∀ t u n s, im.at t = some n → im.at u = some n → t.space? = some s → u.space? = some s → t = u
  apart : ∀ t u a b x y, im.at t = some a → im.at u = some b → t ≠ u → l.span? t a = some x → l.span? u b = some y → Apart x y
  stack : ∀ t a x s, im.at t = some a → l.span? t a = some x → l.stack im = some s → Apart x s
  table : ∀ o ∈ l.files, (importsOf o.module isTable).size ≠ 0 → o.symbols.all (·.kind != .table) = true → im.table = 0
  aligned : ∀ f s n info bytes fixups, im.at (.data f s 0) = some n → l.segment? f s = some (info, bytes, fixups) → n%2^info.align = 0
  /-- Neither data nor a function has a null address. -/
  address : l.options.movable = false → ∀ t n, im.at t = some n → (match t with | .data .. | .slot _ => True | _ => False) → 0 < n
  marks : ∀ name n, im.at (.made name) = some n → l.Marks im n name

/-- **Code.** The function at each number is the one that was selected, with its fields filled in. -/
def Code (l : Link) (im : Image) (m : Module) : Prop :=
  ∀ f i n, im.at (.func f i) = some n → l.Placed m im n (.func f i)

/-- **Data.** So are the bytes at each address when the module starts. -/
def Data (l : Link) (im : Image) (m : Module) : Prop :=
  ∀ f s p n, im.at (.data f s p) = some n → l.Placed m im n (.data f s p)

/-- **Spaces.** Imports, globals, tables, tags and the table of functions have the numbers that they were given. -/
structure Spaces (s : Settings) (l : Link) (im : Image) (m : Module) : Prop where
  placed : ∀ t n, im.at t = some n →
    (match t with | .global .. | .table .. | .tag .. | .outside .. | .slot _ => True | _ => False) → l.Placed m im n t
  imports : ∀ i ∈ m.imports, Wanted s l m im i
  based : Based m

/-- **Exports.** Each is what the inputs mean by its name, and none is missing. -/
structure Exports (s : Settings) (l : Link) (im : Image) (m : Module) : Prop where
  exports : ∀ e ∈ m.exports, (e.space = .memory ∧ e.index = 0 ∧ e.name ∈ l.options.memoryNames) ∨
    (e.space = .func ∧ e.name = relocator ∧ (startup m).loaded.isSome = true) ∨ l.Internal e ∨
      ∃ c ∈ l.exportClaims (l.wrapsCommands im.live im.has) e, c.Holds m im 32 e.index
  required : ∀ name ∈ l.required, ∃ e ∈ m.exports, e.name = name
  table : s.exportTable = true → ∃ e ∈ m.exports, e.name = tableName ∧ e.space = .table

/-- **Startup.** Functions and names of the linker's own: constructors, commands, the start function and what they set. -/
structure Starting (l : Link) (im : Image) (m : Module) : Prop where
  placed : ∀ t n, im.at t = some n → (match t with | .made _ | .command _ => True | _ => False) → l.Placed m im n t
  loads : Loads l m im
  begins : l.Begins m im

/-- **Limits.** Memory and the table have room for everything, and are as the options say. -/
structure Limited (s : Settings) (l : Link) (im : Image) (m : Module) : Prop where
  width : (memory? m).map (·.wide) = some l.options.wide
  movable : isMovable m = l.options.movable
  data : ∀ d ∈ m.data, d.placement = .passive ∨ Lands m (fun _ => memorySize m) d.bytes.size d.placement
  elements : ∀ e ∈ m.elements, Idle e ∨ Lands m (tableSize m) e.items.size e.placement
  initial : ∀ n, s.initialMemory = some n → leastMemory m = n
  heap : ∀ n, s.initialHeap = n → ∀ t ∈ im.stackTop.toList, t+n ≤ leastMemory m
  stack : s.options.movable = false → im.stackTop.isSome = true ∧ s.options.stackSize ≤ leastMemory m
  size : memorySize m ≤ leastMemory m
  limit : (memory? m).map (·.max) = some (match s.maxMemory with
    | some n => some (n/pageSize)
    | none => s.usualLimit (leastMemory m/pageSize))
  imported : ∀ p, s.importMemory = some p → ∃ i ∈ m.imports, isMemory i.item = true ∧ (i.module, i.name) = p
  described : l.loads = true → l.Described s m

/-- **Customs.** The custom sections of the inputs, apart from debug information. `p` has the places that they mention. -/
def Customs (s : Settings) (l : Link) (im : Image) (m : Module) (p : Positions) : Prop :=
  ∀ j ∈ l.joins s.strip, j.name.startsWith ".debug_" = false →
    ∃ c ∈ m.customs, c.name = j.name ∧ ∀ x ∈ j.parts, Joined p l im m j.name c.data x

/-- **Encoding.** The file is an encoding of the module. -/
def Encoded (s : Settings) (l : Link) (m : Module) (p : Positions) (b : ByteArray) : Prop :=
  Tables.decode b = .ok m ∧ Located b m (l.joins s.strip) p

/-- What is left of the typing rules once the other stages hold: those for the tables of the module, for its constant expressions, and
for functions that no stage explains. The bodies of all others are valid by `explained_valid`. The rules are those of `Valid`. -/
structure Tidy (l : Link) (im : Image) (m : Module) (counted : Bool) : Prop where
  functions : ∀ k f, defined? m isFunc m.functions k = some f → Explained l im m k ∨ f.Valid (m.context counted)
  names : ∀ n ∈ m.names, utf8 (letters n)
  types : ∀ p ∈ m.types.toList.zipIdx, p.1.within (p.2+1)
  imports : ∀ i ∈ m.imports.toList, i.item.valid (m.context counted)
  tables : ∀ t ∈ m.tables.toList, t.valid (m.context counted) && t.element.hasDefault
  memories : ∀ l ∈ m.memories.toList, l.memoryValid
  tags : ∀ t ∈ m.tags.toList, tagValid (m.context counted) t
  globals : ∀ p ∈ m.globals.toList.zipIdx ((m.context counted).globals.size-m.globals.size), p.1.Valid (m.context counted) p.2
  exports : ∀ e ∈ m.exports.toList, e.valid (m.context counted)
  exportNames : (m.exports.toList.map (·.name)).Nodup
  start : ∀ f ∈ m.start, (m.context counted).funcType f = some {params := [], results := []}
  elements : ∀ e ∈ m.elements.toList, e.Valid (m.context counted)
  data : ∀ d ∈ m.data.toList, d.Valid (m.context counted)

theorem Tidy.of_valid {l : Link} {im m c} (h : Valid m c) : Tidy l im m c where
  functions := fun k f hf => .inr (h.functions f (by
    unfold defined? at hf
    dsimp only at hf
    split at hf
    · cases hf
    · exact Array.mem_toList_iff.mpr (Array.mem_of_getElem? hf)))
  names := h.names
  types := h.types
  imports := h.imports
  tables := h.tables
  memories := h.memories
  tags := h.tags
  globals := h.globals
  exports := h.exports
  exportNames := h.exportNames
  start := h.start
  elements := h.elements
  data := h.data

/-- **Validity.** Of files that are valid themselves, the linker makes a module that is `Tidy`. With the other stages, that makes it valid
(`tidy_valid`). -/
def Sane (l : Link) (im : Image) (m : Module) (b : ByteArray) : Prop :=
  l.Healthy → ∃ c, counted b = .ok c ∧ Tidy l im m c

theorem related_function {o : ObjectFile} (h : o.Related) {i g fixups} (hg : defined? o.module isFunc o.module.functions i = some g)
    (hf : defined? o.module isFunc o.code i = some fixups) : related o g.body fixups.toList = true := by
  unfold defined? at hg hf
  dsimp only at hg hf
  split at hg
  · cases hg
  · rename_i large
    rw [ite_eq_right large] at hf
    refine h (g, fixups) (List.mem_of_getElem? (i := i-(importsOf o.module isFunc).size) ?_)
    rw [List.getElem?_zip_eq_some]
    exact ⟨by simpa using hg, by simpa using hf⟩

/-- **A tidy module that meets the other stages is valid.** -/
theorem tidy_valid {l : Link} {im m c} (healthy : l.Healthy) (st : Stands.Whole l im m) (h : Tidy l im m c) : Valid m c where
  functions := fun f mem => by
    obtain ⟨k, hk⟩ := Array.getElem?_of_mem (Array.mem_toList_iff.mp mem)
    have hf : defined? m isFunc m.functions ((importsOf m isFunc).size+k) = some f := by
      unfold defined?
      dsimp only
      rw [ite_eq_right (by omega), Nat.add_sub_cancel_left, hk]
    rcases h.functions _ _ hf with e | v
    · exact explained_valid st (fun o m => ⟨(healthy o m).1, fun _ _ _ => related_function (healthy o m).2⟩) hf e
    · exact v
  names := h.names
  types := h.types
  imports := h.imports
  tables := h.tables
  memories := h.memories
  tags := h.tags
  globals := h.globals
  exports := h.exports
  exportNames := h.exportNames
  start := h.start
  elements := h.elements
  data := h.data

/-- All that the last step owes, given the numbers. -/
structure Written (s : Settings) (l : Link) (im : Image) (m : Module) (p : Positions) (b : ByteArray) : Prop where
  code : Code l im m
  data : Data l im m
  spaces : Spaces s l im m
  exports : Exports s l im m
  starting : Starting l im m
  limited : Limited s l im m
  customs : Customs s l im m p
  bytes : Encoded s l m p b
  sane : Sane l im m b

theorem Link.Made.marks {l : Link} {m im n name} (h : l.Made m im n name) : l.Marks im n name := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl
  · exact ⟨h.2.2, h.2.1⟩
  all_goals exact h

/-- **The stages say exactly what the claim does.** -/
theorem right_iff {s : Settings} {l : Link} {b : ByteArray} :
    Right s l b ↔ Chosen l ∧ ∃ k im m p, Keeps l k ∧ Numbers l k im ∧ Written s l im m p b := by
  constructor
  · rintro ⟨valid, m, im, p, decoded, h, starts, located, joined⟩
    refine ⟨h.chosen, ⟨fun t => (im.at t).isSome = true, im.live⟩, im, m, p, ?_, ?_, ?_⟩
    · constructor
      · exact h.direct
      · intro t f ht hf
        obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp ht
        exact h.live t n f hn hf
      · intro t f fixups fx ht hf hx _
        obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp ht
        obtain ⟨here, c, _, _, hc, hh⟩ := h.field hn hf hx
        refine ⟨im, here, c, hc, fun u hu => ?_⟩
        obtain ⟨_, hu⟩ := hh.placed hu
        simp [hu]
      · intro t ht
        rcases ht with ht | ht
        · obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp ht
          obtain ⟨_, i, hi, _⟩ := h.placed _ _ hn
          simp [hi]
        · obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp ht
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, ⟨i, hi, _⟩, _⟩ := h.placed _ _ hn
          simp [hi]
      · intro name mem
        obtain ⟨e, he, rfl⟩ := h.required name mem
        rcases h.exports e he with ⟨_, _, hn⟩ | ⟨_, hn, _⟩ | ⟨_, _, hn, _⟩ | ⟨c, hc, hh⟩
        · exact .inl hn
        · exact .inr (.inl hn)
        · exact .inr (.inr (.inl hn))
        · have same : Kept.has ⟨fun t => (im.at t).isSome = true, im.live⟩ = im.has := by
            funext t
            simp [Kept.has, Image.has]
          refine .inr (.inr (.inr ⟨e.space, c, same.symm ▸ hc, fun u hu => ?_⟩))
          obtain ⟨_, hu⟩ := hh.placed hu
          simp [hu]
    · refine ⟨fun _ => .rfl, rfl, h.distinct, h.apart, h.stack, h.table, fun f s n info bytes fixups hn hs => ?_,
        fun fixed t n hn kind => ?_, fun name n hn => (h.placed _ _ hn).marks⟩
      · obtain ⟨_, _, _, hs', _, _, aligned, _⟩ := h.placed _ _ hn
        cases hs.symm.trans hs'
        exact aligned rfl
      · have fixed : isMovable m = false := h.movable.trans fixed
        cases t <;> try cases kind
        · obtain ⟨_, _, _, _, low, _⟩ := h.placed _ _ hn
          simpa [fixed] using low
        · obtain ⟨low, _⟩ := h.placed _ _ hn
          simpa [fixed] using low
    · exact {
        code := fun _ _ _ => h.placed _ _
        data := fun _ _ _ _ => h.placed _ _
        spaces := ⟨fun t n hn _ => h.placed t n hn, starts.imports, h.based⟩
        exports := ⟨h.exports, h.required, starts.table⟩
        starting := ⟨fun t n hn _ => h.placed t n hn, h.loads, h.begins⟩
        limited := ⟨h.memory, h.movable, starts.data, starts.elements, starts.initial, starts.heap, starts.stack, starts.size,
          starts.limit, starts.imported, starts.described⟩
        customs := joined
        bytes := ⟨decoded, located⟩
        sane := fun healthy => by
          obtain ⟨m', hm, c, hc, hv⟩ := valid healthy
          cases decoded.symm.trans hm
          exact ⟨c, hc, .of_valid hv⟩ }
  · rintro ⟨chosen, k, im, m, p, keeps, numbers, w⟩
    have st : Stands.Whole l im m := {
      placed := fun t n hn kind => by
        cases t with
        | func => exact w.code _ _ _ hn
        | made => exact w.starting.placed _ _ hn trivial
        | data | slot | command => cases kind
        | _ => exact w.spaces.placed _ _ hn trivial
      width := w.limited.width
      commands := fun t n hn => w.starting.placed _ _ hn trivial }
    refine ⟨fun healthy => ⟨m, w.bytes.1, (w.sane healthy).imp fun _ h => ⟨h.1, tidy_valid healthy st h.2⟩⟩, m, im, p, w.bytes.1, ?_, ?_, w.bytes.2, w.customs⟩
    · exact {
        chosen
        placed := fun t n hn => by
          cases t with
          | func => exact w.code _ _ _ hn
          | data => exact w.data _ _ _ _ hn
          | made | command => exact w.starting.placed _ _ hn trivial
          | _ => exact w.spaces.placed _ _ hn trivial
        distinct := numbers.distinct
        apart := numbers.apart
        stack := numbers.stack
        direct := fun f hf => numbers.live ▸ keeps.direct f hf
        live := fun t n f hn hf => numbers.live ▸ keeps.live t f ((numbers.all t).mpr (by simp [hn])) hf
        exports := w.exports.exports
        required := w.exports.required
        memory := w.limited.width
        table := numbers.table
        movable := w.limited.movable
        based := w.spaces.based
        loads := w.starting.loads
        begins := w.starting.begins }
    · exact {
        data := w.limited.data
        elements := w.limited.elements
        imports := w.spaces.imports
        initial := w.limited.initial
        heap := w.limited.heap
        stack := w.limited.stack
        size := w.limited.size
        limit := w.limited.limit
        imported := w.limited.imported
        table := w.exports.table
        described := w.limited.described }

/-! ## The join -/

/-- The four steps of a linker, with whatever records it passes from one to the next. -/
structure Pipeline (σ κ ι : Type) where
  select : Files → List String → Option σ
  mark : σ → Option κ
  place : σ → κ → Option ι
  write : σ → κ → ι → Option ByteArray

def Pipeline.link {σ κ ι : Type} (p : Pipeline σ κ ι) : Linker := fun files args => do
  let x ← p.select files args
  let y ← p.mark x
  p.write x y (← p.place x y)

/-- What those records stand for in the words of the claim. -/
structure Meanings (σ κ ι : Type) where
  selected : σ → Settings → Link → Prop
  kept : σ → κ → Link → Kept → Prop
  placed : σ → κ → ι → Link → Image → Prop

/-- What the owner of each stage has to prove, on the links that meet `on`. Each may use what the earlier stages have
established, and none needs to know how another is proved. -/
structure Pipeline.Correct {σ κ ι : Type} (p : Pipeline σ κ ι) (on : Files → List String → Prop) (excused : Job → Prop)
    (means : Meanings σ κ ι) : Prop where
  selects : ∀ files args j x, on files args → Asks files args j → p.select files args = some x →
    ∃ l, j.Selects l ∧ Chosen l ∧ means.selected x j.settings l
  refuses : ∀ files args j, on files args → Asks files args j → j.Clashes → p.select files args = none
  marks : ∀ x s l y, means.selected x s l → p.mark x = some y → ∃ k, means.kept x y l k ∧ Keeps l k
  places : ∀ x s l y k z, means.selected x s l → means.kept x y l k → Keeps l k → p.place x y = some z →
    ∃ im, means.placed x y z l im ∧ Numbers l k im
  writes : ∀ x s l y k z im b, means.selected x s l → means.kept x y l k → Keeps l k → means.placed x y z l im → Numbers l k im →
    p.write x y z = some b → ∃ m q, Written s l im m q b
  /-- Each step succeeds if the Lean linker links the command. -/
  selecting : ∀ files args j, on files args → Asks files args j → (reference files args).isSome →
    (p.select files args).isSome ∨ excused j
  marking : ∀ files args j x, on files args → Asks files args j → (reference files args).isSome → p.select files args = some x →
    (p.mark x).isSome ∨ excused j
  placing : ∀ files args j x y, on files args → Asks files args j → (reference files args).isSome → p.select files args = some x →
    p.mark x = some y → (p.place x y).isSome ∨ excused j
  writing : ∀ files args j x y z, on files args → Asks files args j → (reference files args).isSome →
    p.select files args = some x → p.mark x = some y → p.place x y = some z → (p.write x y z).isSome ∨ excused j

/-- Proofs of the stages prove the claim. -/
theorem join {σ κ ι : Type} {p : Pipeline σ κ ι} {on excused means} (h : p.Correct on excused means) :
    EquivalentIf on excused p.link where
  accepts files args j here asks made := by
    by_cases ex : excused j
    · exact .inr ex
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp ((h.selecting _ _ _ here asks made).resolve_right ex)
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp ((h.marking _ _ _ _ here asks made hx).resolve_right ex)
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp ((h.placing _ _ _ _ _ here asks made hx hy).resolve_right ex)
    exact .inl (by simpa [Pipeline.link, hx, hy, hz] using (h.writing _ _ _ _ _ _ here asks made hx hy hz).resolve_right ex)
  refuses files args j here asks clash := by simp [Pipeline.link, h.refuses files args j here asks clash]
  right files args j b here asks ok := by
    simp only [Pipeline.link, Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
    obtain ⟨x, hx, y, hy, z, hz, hb⟩ := ok
    obtain ⟨l, selected, chosen, hs⟩ := h.selects _ _ _ _ here asks hx
    obtain ⟨k, hk, keeps⟩ := h.marks _ _ _ _ hs hy
    obtain ⟨im, hi, numbers⟩ := h.places _ _ _ _ _ _ hs hk keeps hz
    obtain ⟨m, q, written⟩ := h.writes _ _ _ _ _ _ _ _ hs hk keeps hi numbers hb
    exact ⟨l, selected, right_iff.mpr ⟨chosen, k, im, m, q, keeps, numbers, written⟩⟩

/-! ## The assumptions hold together -/

/-- The Lean linker cut into steps, though it does all of its work in the first. -/
def own : Pipeline (Job × Link × ByteArray) Unit Unit where
  select files args := do
    let j ← ((Job.read args : Snapshot Job).run files).toOption
    let (b, _) ← (Meaning.link j.settings j.inputs).toOption
    return (j, ← (resolve j.settings.options j.inputs).toOption, b)
  mark _ := some ()
  place _ _ := some ()
  write x _ _ := some x.2.2

def ownMeanings : Meanings (Job × Link × ByteArray) Unit Unit where
  selected x s l := x.1.settings = s ∧ x.2.1 = l ∧ Right s l x.2.2
  kept x _ _ k := ∃ im m p, Keeps x.2.1 k ∧ Numbers x.2.1 k im ∧ Written x.1.settings x.2.1 im m p x.2.2
  placed x _ _ _ im := ∃ m p, Written x.1.settings x.2.1 im m p x.2.2

private theorem own_select {files args} : (own.select files args).isSome = (reference files args).isSome ∧
    ∀ x, own.select files args = some x → (Job.read args : Snapshot Job).run files = .ok x.1 ∧
      resolve x.1.settings.options x.1.inputs = .ok x.2.1 ∧ Sound x.1.settings x.2.1 x.2.2 := by
  unfold own reference Job.link
  cases read : (Job.read args : Snapshot Job).run files with
  | error => simp [Except.toOption, bind, Except.bind, read]
  | ok j =>
    cases made : Meaning.link j.settings j.inputs with
    | error => simp [Except.toOption, bind, Except.bind, read, made, Functor.map, Except.map]
    | ok y =>
      obtain ⟨b, warnings⟩ := y
      obtain ⟨l, selected, sound⟩ := link_sound made
      simp [Except.toOption, bind, Except.bind, read, made, Functor.map, Except.map, selected, sound]

/-- All that `join` assumes can hold at once, on every link: the steps of `own` meet it. Those are made up, so this says nothing
about Bald's. -/
theorem own_correct : own.Correct (fun _ _ => True) (fun _ => False) ownMeanings where
  selects files args j x _ asks ok := by
    obtain ⟨read, selected, sound⟩ := own_select.2 x ok
    cases asks.read.symm.trans read
    obtain ⟨_, _, _, _, kept, _⟩ := sound.preserves
    exact ⟨x.2.1, ⟨_, fun _ => .rfl, selected⟩, kept.chosen, rfl, rfl, sound.right⟩
  refuses files args j _ asks clash := by
    have := reference_equivalent.refuses files args j trivial asks clash
    have same := (own_select (files := files) (args := args)).1
    rw [this] at same
    exact Option.not_isSome_iff_eq_none.mp (by simp [same])
  marks x s l y := by
    rintro ⟨rfl, rfl, right⟩ _
    obtain ⟨_, k, rest⟩ := right_iff.mp right
    obtain ⟨im, m, p, keeps, more⟩ := rest
    exact ⟨k, ⟨im, m, p, keeps, more⟩, keeps⟩
  places x s l y k z := by
    rintro ⟨rfl, rfl, _⟩ ⟨im, m, p, _, numbers, written⟩ _ _
    exact ⟨im, ⟨m, p, written⟩, numbers⟩
  writes x s l y k z im b := by
    rintro ⟨rfl, rfl, _⟩ _ _ ⟨m, p, written⟩ _ ok
    cases ok
    exact ⟨m, p, written⟩
  selecting files args j _ _ made := .inl (own_select.1.trans made)
  marking _ _ _ _ _ _ _ _ := .inl rfl
  placing _ _ _ _ _ _ _ _ _ _ := .inl rfl
  writing _ _ _ _ _ _ _ _ _ _ _ _ := .inl rfl

end WasmLink.Meaning
