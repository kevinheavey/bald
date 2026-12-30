import WasmLinkStages

/-! How Bald's records are read in the words of the claim about WebAssembly links. See clanker-docs/wasm-link-claim.md.

Selection, liveness, layout and the writers are proved apart. They meet here: `Selected` has what selection decides, and `Assigned` the
numbers that layout gives out, both in plain types. `Selected.Fits` and `Assigned.Fits` say what they stand for. Each step is proved with
these in place of the Rust types, so that only the reading of the Rust's own tables depends on how they are stored.

Bald keeps objects in a list, which also has one with the linker's own definitions. A `Row` is an object in that list and a symbol of
it. Functions, globals, tags and tables are counted without imports, since Bald adds imports to an object. -/
namespace WasmLink.Meaning
open CoreLink

/-! ## Files that agree -/

private theorem split_fold [DecidableEq α] : ∀ (pairs : List (String × α)) (known : Std.HashMap String α) (found : Option String),
    (pairs.foldl (init := (known, found)) fun (known, found) (name, x) =>
      match known[name]? with
      | some y => (known, if x = y then found else found <|> some name)
      | none => (known.insert name x, found)).2 = none →
    found = none ∧ ∃ last : Std.HashMap String α, (∀ (n : String) (x : α), known[n]? = some x → last[n]? = some x) ∧
      ∀ p ∈ pairs, last[p.1]? = some p.2
  | [], known, found, h => ⟨h, known, fun _ _ h => h, nofun⟩
  | (name, x) :: pairs, known, found, h => by
    simp only [List.foldl_cons] at h
    split at h
    · rename_i y old
      obtain ⟨none_, last, more, rest⟩ := split_fold pairs _ _ h
      have same : x = y := Decidable.byContradiction fun ne => by simp [ne] at none_
      subst same
      exact ⟨by simpa using none_, last, more, List.forall_mem_cons.mpr ⟨more _ _ old, rest⟩⟩
    · rename_i old
      obtain ⟨none_, last, more, rest⟩ := split_fold pairs _ _ h
      refine ⟨none_, last, fun n z hz => more n z ?_, List.forall_mem_cons.mpr ⟨more _ _ (by simp), rest⟩⟩
      rw [Std.HashMap.getElem?_insert]
      split
      · rename_i eq; rw [eq_of_beq eq, hz] at old; cases old
      · exact hz

theorem Link.split_none [DecidableEq α] {l : Link} {f : Row → Option α} (h : l.split f = none) {r q : Row} {s t : Symbol} {x y : α} {name : String}
    (hs : l.symbol? r = some s) (ht : l.symbol? q = some t) (ns : name ∈ l.speaks s) (nt : name ∈ l.speaks t)
    (hx : f r = some x) (hy : f q = some y) : x = y := by
  obtain ⟨_, last, _, all⟩ := split_fold _ _ _ h
  have a := all (name, x) (List.mem_flatMap.mpr ⟨r, l.mem_rows hs, by simp [hs, hx, ns]⟩)
  have b := all (name, y) (List.mem_flatMap.mpr ⟨q, l.mem_rows ht, by simp [ht, hy, nt]⟩)
  exact Option.some.inj (a.symm.trans b)

/-- **In a link that the claim is about, files that define or call a function by one name give it one type.** -/
theorem Link.same_type {l : Link} (h : l.beyond = none) {r q : Row} {s t : Symbol} {x y : FuncType}
    {name : String} (hs : l.symbol? r = some s) (ht : l.symbol? q = some t) (ns : name ∈ l.speaks s) (nt : name ∈ l.speaks t)
    (hx : l.signature r = some x) (hy : l.signature q = some y) : x = y := by
  refine l.split_none ?_ hs ht ns nt hx hy
  unfold beyond at h
  cases e : l.split l.signature with
  | none => rfl
  | some => simp [e] at h

/-- What no input defines is in no file. -/
theorem Link.undefined_file {l : Link} {f i s name t offset} (h : l.undefined f i s name = .ok (.thing t offset)) : t.file? = none := by
  have load : ∀ {t offset}, (do
      if s.kind = .func then
        return .thing (.outside "env" name (.func (← must (l.missingType f i name) s!"unsupported type of {s.name}"))) 0
      return .thing (l.options.loaderAddress s.kind name) 0 : Result Referent) = .ok (.thing t offset) → t.file? = none := by
    intro t offset h
    split at h
    · obtain ⟨_, _, h⟩ := bind_ok.mp h
      cases h; rfl
    · cases h; rfl
  unfold Link.undefined at h
  dsimp only at h
  repeat' split at h
  all_goals first
    | exact load h
    | (cases h; done)
    | (cases h; rfl)
    | (obtain ⟨_, _, h⟩ := bind_ok.mp h; first | exact load h | (cases h; rfl) | skip)
  all_goals first
  | (cases h; rfl)
  | obtain ⟨_, _, h⟩ := bind_ok.mp h
    repeat' split at h
    all_goals first
      | exact load h
      | (cases h; rfl)
      | (obtain ⟨_, _, h⟩ := bind_ok.mp h
         first
         | (cases h; done)
         | (cases h; rfl)
         | (obtain ⟨_, _, h⟩ := bind_ok.mp h; cases h; rfl))

theorem Link.definition_func {l : Link} {f g j offset : Nat} {s : Symbol} (h : l.definition f s = .ok (.thing (.func g j) offset)) :
    s.kind = .func ∧ s.definition = .index j ∧ f = g := by
  unfold definition at h
  split at h
  case h_1 a b => cases h; exact ⟨a, b, rfl⟩
  case h_6 => obtain ⟨_, _, h⟩ := bind_ok.mp h; cases h
  all_goals cases h

/-- **So a call that means a function of a file finds it with the type that it asks for,** and doesn't trap. -/
theorem Link.callee_file {l : Link} (h : l.beyond = none) (right : Chosen l) {f i g j offset : Nat} {s : Symbol} {type found : FuncType}
    (hs : l.symbol? (f, i) = some s) (kind : s.kind = .func) (calls : l.calls f i = true) (declared : l.declared f i = some type)
    (means : l.referent f i = .ok (.thing (.func g j) offset)) (there : l.typeOf (.func g j) = some found) : found = type := by
  have typed : ∀ {r : Row} {t : Symbol}, l.symbol? r = some t → t.definition = .index j → r.1 = g → l.declared r.1 r.2 = some found := by
    intro r t ht hd hg
    obtain ⟨o, file, sym⟩ := Option.bind_eq_some_iff.mp ht
    subst hg
    rw [← there]
    simp [typeOf, Link.declared, file, sym, hd]
  have must_ok : ∀ {α : Type} {x : Option α} {m : String} {y : α}, must x m = .ok y → x = some y := by
    intro α x m y e; cases x <;> cases e; rfl
  unfold referent at means
  obtain ⟨o, file, means⟩ := bind_ok.mp means
  obtain ⟨s', sym, means⟩ := bind_ok.mp means
  have : s' = s := by simpa [symbol?, must_ok file, must_ok sym] using hs
  subst this
  dsimp only at means
  split at means
  · obtain ⟨_, _, means⟩ := bind_ok.mp means
    obtain ⟨_, d, rfl⟩ := definition_func means
    exact Option.some.inj ((typed hs d rfl).symm.trans declared)
  rename_i shared
  have shared : Symbol.isLocal s' = false := by simpa using shared
  split at means
  · rename_i c chosen
    obtain ⟨d, at_, means⟩ := bind_ok.mp means
    obtain ⟨_, _, means⟩ := bind_ok.mp means
    obtain ⟨kd, hd, hg⟩ := definition_func means
    have at_ := must_ok at_
    have offered := right.offered _ _ chosen
    simp only [offers, at_, Option.any_some, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at offered
    refine l.same_type h (name := l.options.means s'.name) at_ hs ?_ ?_ (by simp [signature, at_, kd, hd, typed at_ hd hg])
      (by simp [signature, hs, kind, calls, declared])
    · by_cases same : l.options.means d.name = d.name <;> simp [speaks, offered.2.1.2, hd, same, ← offered.2.1.1]
    · by_cases same : l.options.means s'.name = s'.name <;> by_cases missing : s'.definition = .undefined <;>
        simp [speaks, shared, missing, same]
  · exact absurd (undefined_file means) (by simp [Thing.file?])

/-! ## Selection -/

/-- What a symbol of an object stands for. -/
inductive Held where
  /-- Left undefined. -/
  | missing (kind : SymbolKind)
  /-- A function, global, tag or table of the object, counted without imports. -/
  | item (kind : SymbolKind) (n : Nat)
  /-- A place in a data segment. -/
  | data (segment offset : Nat)
  | number (address : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- What selects the imports of a kind. -/
def _root_.WasmLink.SymbolKind.test : SymbolKind → External → Bool
  | .func => isFunc | .global => isGlobal | .tag => isTag | .table => isTable | _ => fun _ => false

/-- The number of an item without the imports of its file. None if it is an import. -/
def _root_.WasmLink.ObjectFile.own (o : ObjectFile) (kind : SymbolKind) (i : Nat) : Option Nat :=
  let n := (importsOf o.module kind.test).size
  if i < n then none else some (i-n)

/-- What a definition in file `o` stands for. -/
def _root_.WasmLink.ObjectFile.held (o : ObjectFile) (s : Symbol) : Option Held :=
  match s.definition with
  | .undefined => some (.missing s.kind)
  | .index n => (o.own s.kind n).map (.item s.kind)
  | .data segment offset _ => some (.data segment offset)
  | .absolute a _ => some (.number a)
  | .custom _ => none

/-- **What selection decides.** -/
structure Selected where
  /-- The place of a file of the link in Bald's list of objects. -/
  object : Nat → Nat
  symbol : Row → Option Held
  /-- The symbol that stands for another one everywhere. -/
  resolve : Row → Row
  /-- The names of the linker's own definitions. -/
  made : Row → Option String

namespace Selected

/-- Where a reference from file `f` leads. -/
abbrev to (x : Selected) (f i : Nat) : Row := x.resolve (x.object f, i)

/-- **How that stands for a link.** Selection owes this, and the later steps use it. -/
structure Fits (x : Selected) (l : Link) : Prop where
  apart : ∀ f g, f < l.files.size → g < l.files.size → x.object f = x.object g → f = g
  /-- Bald's object defines what the file does. It can have more symbols. Copies that COMDAT groups drop may be undefined. -/
  defined : ∀ f i o s, l.files[f]? = some o → o.symbols[i]? = some s → s.kind ≠ .section_ → l.defines (f, i) = true →
    x.symbol (x.object f, i) = o.held s
  undefined : ∀ f i s, l.symbol? (f, i) = some s → s.definition = .undefined → x.symbol (x.object f, i) = some (.missing s.kind)
  /-- A local symbol stands for itself. -/
  own : ∀ f i s, l.symbol? (f, i) = some s → s.kind ≠ .section_ → Symbol.isLocal s = true → x.to f i = (x.object f, i)
  /-- Other names go to the definition that was chosen. Under `--wrap`, that can be another symbol for the same. -/
  chosen : ∀ f i s c, l.symbol? (f, i) = some s → s.kind ≠ .section_ → Symbol.isLocal s = false →
    l.chosen[l.options.means s.name]? = some c → (x.to f i).1 = x.object c.1 ∧ x.symbol (x.to f i) = x.symbol (x.object c.1, c.2) ∧
      (l.options.wraps = [] → x.to f i = (x.object c.1, c.2))
  /-- Without one, to a definition of the linker's own, or to an undefined symbol. -/
  rest : ∀ f i s, l.symbol? (f, i) = some s → s.kind ≠ .section_ → Symbol.isLocal s = false →
    l.chosen[l.options.means s.name]? = none →
      x.symbol (x.to f i) = some (.missing s.kind) ∧ x.made (x.to f i) = none ∨
      x.made (x.to f i) = some (l.options.means s.name) ∧ l.makes s.kind (l.options.means s.name) = true
  /-- Files agree on what names are. The claim is not about other links. Bald gives them functions that trap. -/
  agreed : l.beyond = none
  /-- The linker's own definitions are in no file. -/
  made : ∀ f i, f < l.files.size → (x.made (x.object f, i)).isSome = false

end Selected

/-- **The numbers that layout gives out.** Things of files go by Bald's object and its own count. -/
structure Assigned where
  /-- Functions, globals, tags and tables, by their kind. -/
  item : SymbolKind → Row → Option Nat
  /-- The address of each data segment. -/
  data : Row → Option Nat
  /-- The address of a string: its object, segment and place in it. -/
  string : Nat → Nat → Nat → Option Nat
  made : String → Option Nat
  /-- Imports, by module, name and type. -/
  outside : String → String → Shape → Option Nat
  /-- The table entries of functions. -/
  slot : Thing → Option Nat
  /-- The functions that wrap exported commands. -/
  command : Thing → Option Nat
  /-- What Bald has as the value of a symbol. -/
  value : Row → Option Nat
  live : List Nat
  table : Nat
  tableBase : Nat
  threadBase : Nat
  threadSize : Nat
  threadAlign : Nat
  stackTop : Option Nat

namespace Assigned

/-- The number of a thing. -/
def number (a : Assigned) (x : Selected) (l : Link) : Thing → Option Nat
  | .func f i => item .func f i
  | .global f i => item .global f i
  | .table f i => item .table f i
  | .tag f i => item .tag f i
  | .data f s p => do
    let (info, _, _) ← l.segment? f s
    if Segment.strings info then a.string (x.object f) s p else if p = 0 then a.data (x.object f, s) else none
  | .outside module name shape => a.outside module name shape
  | .slot t => a.slot t
  | .made name => a.made name
  | .command t => a.command t
where
  item (kind : SymbolKind) (f i : Nat) : Option Nat := do a.item kind (x.object f, ← (← l.files[f]?).own kind i)

/-- **How the numbers stand for an image.** `Numbers` is then about `im`, and code, data, exports and the other sections are written
from it. -/
structure Fits (a : Assigned) (x : Selected) (l : Link) (im : Image) : Prop where
  number : ∀ t, im.at t = a.number x l t
  live : im.live = a.live
  table : im.table = a.table
  tableBase : im.tableBase = a.tableBase
  threadBase : im.threadBase = a.threadBase
  threadSize : im.threadSize = a.threadSize
  threadAlign : im.threadAlign = a.threadAlign
  stackTop : im.stackTop = a.stackTop
  /-- The value of the symbol that a reference goes to is the number of what the reference means. The addresses that a loader supplies
  are in globals. For those, the value is not an address. -/
  means : ∀ f i t offset v n, l.referent f i = .ok (.thing t offset) → (l.vacated im t).isLoaderAddress = false →
    a.value (x.to f i) = some v → im.at t = some n → v = n+offset
  /-- What a symbol with a value means is in the image. This isn't about data: without `--gc-sections`, Bald gives a value to the symbol of a
  string that nothing uses, but the image has only strings that something asks for. -/
  there : ∀ f i t offset, l.referent f i = .ok (.thing t offset) → (l.vacated im t).isLoaderAddress = false →
    (a.value (x.to f i)).isSome = true → (∀ g s p, t ≠ .data g s p) → (im.at t).isSome = true
  fixed : ∀ f i n v, l.referent f i = .ok (.number n) → a.value (x.to f i) = some v → v = n
  /-- Data that nothing defines is at zero. -/
  null : ∀ f i s v, l.symbol? (f, i) = some s → s.kind = .data → l.referent f i = .ok .null → a.value (x.to f i) = some v → v = 0

end Assigned

/-! ## The records of each step -/

/-- **The meaning of Bald's records**, given how the Rust's are read as those above. `κ` and `ι` are what liveness and layout return.
`kept` is what liveness has marked, which that stage reads. -/
def bald {σ κ ι : Type} (settings : σ → Settings) (selected : σ → Selected) (kept : σ → κ → Link → Kept → Prop)
    (assigned : σ → κ → ι → Assigned) : Meanings σ κ ι where
  selected x s l := settings x = s ∧ (selected x).Fits l ∧ l.options = s.options
  kept := kept
  placed x y z l im := (assigned x y z).Fits (selected x) l im

end WasmLink.Meaning
