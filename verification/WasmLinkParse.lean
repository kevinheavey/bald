import WasmLinkReadObject

/-! How Bald reads the symbol table of an object file, as a reader of plain values. verification/aeneas/WasmParseSymbols.lean proves
that the Rust is this reader, errors included. Here it is compared with the Lean linker's: what both accept they read alike
(`symbols_agree`). -/
namespace WasmLink.Parse
open CoreLink

/-- A symbol as Bald keeps it. Numbers that its kind has no use for are zero. -/
structure Row where
  kind : SymbolKind
  flags : Nat
  index : Nat
  offset : Nat := 0
  size : Nat := 0
  alignment : Nat := 0
  name : String
  deriving Repr, DecidableEq

/-- What a symbol can refer to in the rest of the file. -/
structure Tables where
  /-- Module and name of each import, by the kind of symbol that stands for it. -/
  imports : SymbolKind → List (String × String)
  /-- How many items the file defines itself. -/
  defined : SymbolKind → Nat
  /-- The size of each data segment. -/
  data : List Nat
  /-- Addresses have 64 bits. -/
  wide : Bool
  sections : Nat

/-- Bald wants names in UTF-8. -/
def text : Get String := do
  let b ← Codec.blob.get
  Get.check b.validateUTF8 "a name is not in UTF-8"
  return spell b

def address (wide : Bool) : Get Nat := (Codec.unsigned (if wide then 64 else 32)).get

/-- What one symbol says: its row, whether it fixes the module or field of its import, and the import that gave it its name. -/
structure Read where
  row : Row
  constrained : Bool := false
  named : Option (SymbolKind × Nat) := none

/-- A symbol for an item of an index space. `named` has the imports that gave a symbol its name before. -/
def indexed (t : Tables) (named : List (SymbolKind × Nat)) (kind : SymbolKind) (flags : Nat) : Get Read := do
  let index ← Codec.u32.get
  if flags.testBit 4 then
    match (t.imports kind)[index]? with
    | none => .fail "invalid imported symbol index"
    | some (module, name) =>
      if flags.testBit 6 then return { row := { kind, flags, index, name := ← text }, constrained := true }
      else do
        Get.check (!named.contains (kind, index)) "duplicate symbol name"
        return { row := { kind, flags, index, name }, constrained := module != "env", named := some (kind, index) }
  else do
    Get.check (decide ((t.imports kind).length ≤ index ∧ index < (t.imports kind).length+t.defined kind)) "invalid defined symbol index"
    return { row := { kind, flags, index, name := ← text } }

/-- A symbol for data. -/
def data (t : Tables) (flags : Nat) : Get Read := do
  let name ← text
  if flags.testBit 4 then return { row := { kind := .data, flags, index := 0, name } }
  else if flags &&& 3 = 3 then do
    let size ← address t.wide
    let alignment := (← Get.byte).toNat
    Get.check (decide (alignment < if t.wide then 64 else 32)) "invalid common alignment"
    return { row := { kind := .data, flags, index := 0, size, alignment, name } }
  else do
    let index ← Codec.u32.get
    let offset ← address t.wide
    let size ← address t.wide
    Get.check (flags.testBit 9 || (t.data[index]?).any (offset ≤ ·)) "invalid data symbol"
    return { row := { kind := .data, flags, index, offset, size, name } }

def section_ (t : Tables) (flags : Nat) : Get Read := do
  let index ← Codec.u32.get
  Get.check (decide (index < t.sections)) "invalid section symbol"
  return { row := { kind := .section_, flags, index, name := "" } }

def kinds : List (UInt8 × SymbolKind) := [(0, .func), (1, .data), (2, .global), (3, .section_), (4, .tag), (5, .table)]

/-- What follows the kind and the flags of a symbol. -/
def body (t : Tables) (named : List (SymbolKind × Nat)) (kind : UInt8) (flags : Nat) : Get Read :=
  match kinds.lookup kind with
  | none => .fail "unsupported symbol kind"
  | some .data => data t flags
  | some .section_ => section_ t flags
  | some kind => indexed t named kind flags

/-- One symbol. -/
def symbol (t : Tables) (named : List (SymbolKind × Nat)) : Get Read := do
  let kind ← Get.byte
  let flags ← Codec.u32.get
  Get.check ((flags &&& 3 != 3 || (kind == 1 && !flags.testBit 4)) && (!flags.testBit 9 || kind == 1)) "invalid common/absolute symbol flags"
  Get.check (!(kind == 1 && flags.testBit 8 && flags.testBit 9)) "TLS data symbol cannot be absolute"
  let read ← body t named kind flags
  Get.check (!(flags.testBit 4 && flags &&& 3 == 2)) "undefined local symbol"
  Get.check (!(flags.testBit 4 && flags &&& 3 == 1 && (kind == 2 || kind == 4 || kind == 5))) "undefined weak global, tag or table symbol"
  return read

/-- `n` symbols, after those in `found`. -/
def symbols (t : Tables) : Nat → List Read → Get (List Read)
  | 0, found => pure found
  | n+1, found => do symbols t n (found ++ [← symbol t (found.filterMap (·.named))])

/-- The whole table. -/
def table (t : Tables) : Get (List Read) := do symbols t (← Codec.u32.get) []

/-! ## The Lean linker reads the same -/

theorem get_bind {g : Get α} {f : α → Get β} {b : ByteArray} {p q : Nat} {y : β} :
    (g >>= f) b p = .ok (y, q) ↔ ∃ x r, g b p = .ok (x, r) ∧ f x b r = .ok (y, q) := by
  simp only [Bind.bind]
  cases g b p with
  | error => simp
  | ok x =>
    obtain ⟨x, r⟩ := x
    exact ⟨fun h => ⟨x, r, rfl, h⟩, fun ⟨_, _, e, h⟩ => by cases e; exact h⟩

theorem get_map {g : Get α} {f : α → β} {b : ByteArray} {p q : Nat} {y : β} :
    (f <$> g) b p = .ok (y, q) ↔ ∃ x, g b p = .ok (x, q) ∧ f x = y := by
  constructor
  · intro h
    obtain ⟨x, r, read, h⟩ := get_bind.1 h
    simp only [Function.comp, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨x, read, rfl⟩
  · rintro ⟨x, read, rfl⟩
    exact get_bind.2 ⟨x, q, read, rfl⟩

theorem get_pure {x y : α} {b : ByteArray} {p q : Nat} : (pure x : Get α) b p = .ok (y, q) ↔ x = y ∧ p = q := by
  simp [Pure.pure]

theorem get_check {test : Bool} {reason : String} {f : Unit → Get β} {b : ByteArray} {p q : Nat} {y : β} :
    (Get.check test reason >>= f) b p = .ok (y, q) ↔ test = true ∧ f () b p = .ok (y, q) := by
  cases test
  · simp [Get.check, Get.fail, Bind.bind]
  · simp [Get.check, Bind.bind, Pure.pure]

theorem get_fail {reason : String} {b : ByteArray} {p q : Nat} {y : β} : ¬ (Get.fail reason : Get β) b p = .ok (y, q) := by
  simp [Get.fail]

theorem text_name {b : ByteArray} {p q : Nat} {x : String} (h : text b p = .ok (x, q)) : Codec.name.get b p = .ok (x, q) := by
  unfold text at h
  obtain ⟨s, r, read, h⟩ := get_bind.1 h
  obtain ⟨_, h⟩ := get_check.1 h
  exact get_bind.2 ⟨s, r, read, h⟩

/-- A number that fits a narrow address is the same number in a wide one. -/
theorem address_wide {wide : Bool} {b : ByteArray} {p q n : Nat} (h : address wide b p = .ok (n, q)) :
    (Codec.unsigned 64).get b p = .ok (n, q) := by
  cases wide with
  | true => exact h
  | false =>
    obtain ⟨fits, k, pos, le, more⟩ := (getUnsigned_iff 32 (by decide) b p n q).1 h
    exact (getUnsigned_iff 64 (by decide) b p n q).2 ⟨Nat.lt_trans fits (by decide), k, pos, by omega, more⟩

/-- The rest of the file is the same for both. -/
structure Fits (t : Tables) (n : Numbered) : Prop where
  made : n = number n.module n.sections
  imports : ∀ kind space, kind.space = some space →
    t.imports kind = (importsIn n.module space).toList.map fun i => (n.module.imports[i]?).elim ("", "") fun x => (x.module, x.name)
  defined : ∀ kind space, kind.space = some space → t.defined kind = n.module.defined space
  data : t.data = n.module.data.toList.map (·.bytes.size)
  sections : t.sections = n.sections.size

/-- The import that stands for an undefined symbol is the one that its row names. -/
def Imported (n : Numbered) (r : Row) (i : Nat) : Prop :=
  ∃ space, r.kind.space = some space ∧ (importsIn n.module space)[r.index]? = some i

/-- A row and a symbol of the Lean linker say the same. -/
structure Shows (n : Numbered) (r : Row) (s : Symbol) : Prop where
  kind : r.kind = s.kind
  flags : r.flags = s.flags
  /-- Bald gives section symbols no name. -/
  name : s.kind ≠ .section_ → r.name = s.name
  undefined : r.flags.testBit 4 = true ↔ s.definition = .undefined
  import_ : ∀ i, s.import_ = some i ↔ s.definition = .undefined ∧ Imported n r i
  definition : match s.definition with
    | .undefined => True
    | .index i => r.index = i
    | .data segment offset size => r.index = segment ∧ r.offset = offset ∧ r.size = size ∧ r.flags.testBit 9 = false
    | .absolute address size => r.offset = address ∧ r.size = size ∧ r.flags.testBit 9 = true
    | .custom i => n.customs[r.index]? = some (some i)

private theorem indexed_agree {t : Tables} {n : Numbered} (fits : Fits t n) {named kind space flags b p q q' x s}
    (known : kind.space = some space) (h : indexed t named kind flags b p = .ok (x, q))
    (k : WasmLink.indexed n kind (importsIn n.module space) flags b p = .ok (s, q')) : q = q' ∧ Shows n x.row s := by
  unfold indexed at h
  unfold WasmLink.indexed at k
  obtain ⟨index, r, read, h⟩ := get_bind.1 h
  obtain ⟨index', r', read', k⟩ := get_bind.1 k
  cases read.symm.trans read'
  have same := fits.imports kind space known
  by_cases undefined : flags.testBit 4 = true
  · simp only [undefined, ite_true] at h
    cases found : (importsIn n.module space)[index]? with
    | none =>
      have : (t.imports kind)[index]? = none := by rw [same]; simp [found]
      rw [this] at h
      exact absurd h get_fail
    | some i =>
      have at_ : (t.imports kind)[index]? = some ((n.module.imports[i]?).elim ("", "") fun x => (x.module, x.name)) := by
        rw [same]; simp [found]
      rw [at_] at h
      have shows (name name' : String) (e : name = name') : Shows n { kind, flags, index, name }
          { name := name', kind, definition := .undefined, import_ := some i, flags } := {
        kind := rfl, flags := rfl, name := fun _ => e, undefined := by simp [undefined]
        import_ := fun j => by
          constructor
          · rintro e; cases e; exact ⟨rfl, space, known, found⟩
          · rintro ⟨_, space', known', found'⟩
            cases known.symm.trans known'
            exact found.symm.trans found'
        definition := trivial }
      by_cases explicit : flags.testBit 6 = true
      · simp only [explicit, ite_true] at h
        obtain ⟨name, r2, read, h⟩ := get_bind.1 h
        obtain ⟨rfl, rfl⟩ := get_pure.1 h
        simp only [undefined, explicit, Bool.not_true, Bool.false_or, ite_true] at k
        obtain ⟨_, _, got, k⟩ := get_bind.1 k
        obtain ⟨_, got', rfl⟩ := get_map.1 got
        cases (text_name read).symm.trans got'
        simp only [Bool.false_eq_true, ite_false, found] at k
        split at k
        · exact absurd k get_fail
        · obtain ⟨rfl, rfl⟩ := get_pure.1 k
          exact ⟨rfl, shows _ _ rfl⟩
      · simp only [explicit, Bool.false_eq_true, ite_false] at h
        obtain ⟨_, h⟩ := get_check.1 h
        obtain ⟨rfl, rfl⟩ := get_pure.1 h
        simp only [undefined, explicit, Bool.not_true, Bool.or_self, Bool.false_eq_true, ite_false] at k
        obtain ⟨_, _, got, k⟩ := get_bind.1 k
        obtain ⟨rfl, rfl⟩ := get_pure.1 got
        simp only [found] at k
        split at k
        · exact absurd k get_fail
        · obtain ⟨rfl, rfl⟩ := get_pure.1 k
          exact ⟨rfl, shows _ _ (by cases n.module.imports[i]? <;> rfl)⟩
  · simp only [undefined, Bool.false_eq_true, ite_false] at h
    obtain ⟨_, h⟩ := get_check.1 h
    obtain ⟨name, r2, read, h⟩ := get_bind.1 h
    obtain ⟨rfl, rfl⟩ := get_pure.1 h
    simp only [undefined, Bool.not_false, Bool.true_or, ite_true] at k
    obtain ⟨_, _, got, k⟩ := get_bind.1 k
    obtain ⟨_, got', rfl⟩ := get_map.1 got
    cases (text_name read).symm.trans got'
    obtain ⟨rfl, rfl⟩ := get_pure.1 k
    exact ⟨rfl, { kind := rfl, flags := rfl, name := fun _ => rfl, undefined := by simp [undefined], import_ := by simp, definition := rfl }⟩

private theorem data_agree {t : Tables} {n : Numbered} {flags b p q q' x name mid} {s : Symbol}
    (h : data t flags b p = .ok (x, q)) (read : Codec.name.get b p = .ok (name, mid))
    (k : (do let definition ← if flags.testBit 4 then pure .undefined else do
               let segment ← Codec.u32.get
               let offset ← (Codec.unsigned 64).get
               let size ← (Codec.unsigned 64).get
               pure (if flags.testBit 9 then .absolute offset size else .data segment offset size)
             return { name, kind := .data, definition, import_ := none, flags } : Get Symbol) b mid = .ok (s, q'))
    (ordinary : flags &&& 3 ≠ 3) : q = q' ∧ Shows n x.row s := by
  unfold data at h
  obtain ⟨name', r, got, h⟩ := get_bind.1 h
  cases (text_name got).symm.trans read
  by_cases undefined : flags.testBit 4 = true
  · simp only [undefined, ite_true] at h k
    obtain ⟨rfl, rfl⟩ := get_pure.1 h
    obtain ⟨_, _, e, k⟩ := get_bind.1 k
    obtain ⟨rfl, rfl⟩ := get_pure.1 e
    obtain ⟨rfl, rfl⟩ := get_pure.1 k
    refine ⟨rfl, { kind := rfl, flags := rfl, name := fun _ => rfl, undefined := ?_, import_ := ?_, definition := trivial }⟩
    · simp [undefined]
    · simp [Imported, SymbolKind.space]
  · simp only [undefined, ordinary, Bool.false_eq_true, ite_false] at h k
    obtain ⟨segment, r1, a, h⟩ := get_bind.1 h
    obtain ⟨offset, r2, c, h⟩ := get_bind.1 h
    obtain ⟨size, r3, d, h⟩ := get_bind.1 h
    obtain ⟨_, h⟩ := get_check.1 h
    obtain ⟨rfl, rfl⟩ := get_pure.1 h
    obtain ⟨_, _, a', k⟩ := get_bind.1 k
    cases a.symm.trans a'
    obtain ⟨_, _, c', k⟩ := get_bind.1 k
    cases (address_wide c).symm.trans c'
    obtain ⟨_, _, d', k⟩ := get_bind.1 k
    cases (address_wide d).symm.trans d'
    obtain ⟨_, _, e, k⟩ := get_bind.1 k
    obtain ⟨rfl, rfl⟩ := get_pure.1 e
    obtain ⟨rfl, rfl⟩ := get_pure.1 k
    refine ⟨rfl, { kind := rfl, flags := rfl, name := fun _ => rfl, undefined := ?_, import_ := ?_, definition := ?_ }⟩ <;>
      by_cases absolute : flags.testBit 9 = true <;> simp [absolute, undefined]

private theorem section_agree {t : Tables} {n : Numbered} {flags b p q q' x} {s : Symbol} (defined : flags.testBit 4 = false)
    (h : section_ t flags b p = .ok (x, q))
    (k : (do let i ← n.custom (← Codec.u32.get)
             return { name := (n.module.customs[i]?).elim "" (·.name), kind := .section_, definition := .custom i, import_ := none, flags } :
        Get Symbol) b p = .ok (s, q')) : q = q' ∧ Shows n x.row s := by
  unfold section_ at h
  obtain ⟨index, r, read, h⟩ := get_bind.1 h
  obtain ⟨_, h⟩ := get_check.1 h
  obtain ⟨rfl, rfl⟩ := get_pure.1 h
  obtain ⟨_, _, got, k⟩ := get_bind.1 k
  cases read.symm.trans got
  obtain ⟨i, _, at_, k⟩ := get_bind.1 k
  obtain ⟨rfl, rfl⟩ := get_pure.1 k
  unfold Numbered.custom at at_
  cases found : n.customs[index]? with
  | none => rw [found] at at_; exact absurd at_ get_fail
  | some x =>
    cases x with
    | none => rw [found] at at_; exact absurd at_ get_fail
    | some j =>
      rw [found] at at_
      obtain ⟨rfl, rfl⟩ := get_pure.1 at_
      exact ⟨rfl, { kind := rfl, flags := rfl, name := by simp, undefined := by simp [defined], import_ := by simp, definition := found }⟩

private theorem body_kinds {t : Tables} {named kind flags b p x q} (h : body t named kind flags b p = .ok (x, q)) :
    kind = 0 ∨ kind = 1 ∨ kind = 2 ∨ kind = 3 ∨ kind = 4 ∨ kind = 5 := by
  unfold body at h
  cases known : kinds.lookup kind with
  | none => rw [known] at h; exact absurd h get_fail
  | some k =>
    obtain ⟨l, r, e, _⟩ := List.lookup_eq_some_iff.1 known
    have mem : (kind, k) ∈ kinds := e ▸ List.mem_append_right _ (.head _)
    simp only [kinds, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at mem
    rcases mem with h | h | h | h | h | h <;> simp [h.1]

private theorem indexed_flags {t : Tables} {named kind flags b p x q} (h : indexed t named kind flags b p = .ok (x, q)) : x.row.flags = flags := by
  unfold indexed at h
  obtain ⟨index, _, _, h⟩ := get_bind.1 h
  split at h
  · generalize (t.imports _)[index]? = o at h
    rcases o with _ | ⟨_, _⟩
    · exact absurd h get_fail
    · dsimp only at h
      split at h
      · obtain ⟨_, _, _, h⟩ := get_bind.1 h
        cases h; rfl
      · obtain ⟨_, h⟩ := get_check.1 h
        cases h; rfl
  · obtain ⟨_, h⟩ := get_check.1 h
    obtain ⟨_, _, _, h⟩ := get_bind.1 h
    cases h; rfl

private theorem body_flags {t : Tables} {named kind flags b p x q} (h : body t named kind flags b p = .ok (x, q)) : x.row.flags = flags := by
  unfold body at h
  cases known : kinds.lookup kind with
  | none => rw [known] at h; exact absurd h get_fail
  | some k =>
    rw [known] at h
    cases k with
    | func | global | tag | table => exact indexed_flags h
    | data =>
      obtain ⟨_, _, _, h⟩ := get_bind.1 h
      split at h
      · cases h; rfl
      split at h
      · obtain ⟨_, _, _, h⟩ := get_bind.1 h
        obtain ⟨_, _, _, h⟩ := get_bind.1 h
        obtain ⟨_, h⟩ := get_check.1 h
        cases h; rfl
      · obtain ⟨_, _, _, h⟩ := get_bind.1 h
        obtain ⟨_, _, _, h⟩ := get_bind.1 h
        obtain ⟨_, _, _, h⟩ := get_bind.1 h
        obtain ⟨_, h⟩ := get_check.1 h
        cases h; rfl
    | section_ =>
      obtain ⟨_, _, _, h⟩ := get_bind.1 h
      obtain ⟨_, h⟩ := get_check.1 h
      cases h; rfl

/-- Only a variable has the kind with this number. -/
private theorem body_data {t : Tables} {named flags b p x q} (h : body t named 1 flags b p = .ok (x, q)) : x.row.kind = .data := by
  have h : data t flags b p = .ok (x, q) := h
  obtain ⟨_, _, _, h⟩ := get_bind.1 h
  split at h
  · cases h; rfl
  split at h
  · obtain ⟨_, _, _, h⟩ := get_bind.1 h
    obtain ⟨_, _, _, h⟩ := get_bind.1 h
    obtain ⟨_, h⟩ := get_check.1 h
    cases h; rfl
  · obtain ⟨_, _, _, h⟩ := get_bind.1 h
    obtain ⟨_, _, _, h⟩ := get_bind.1 h
    obtain ⟨_, _, _, h⟩ := get_bind.1 h
    obtain ⟨_, h⟩ := get_check.1 h
    cases h; rfl

/-- No symbol is both weak and local, none is local and undefined, and only a variable can have a fixed address. -/
def Bound (kind : SymbolKind) (flags : Nat) : Prop :=
  flags &&& 3 ≠ 3 ∧ (flags.testBit 4 = true → flags &&& 3 ≠ 2) ∧ (flags.testBit 9 = true → kind = .data)

/-- What both accept at the start of a symbol, they read alike. -/
theorem symbol_agree {t : Tables} {n : Numbered} (fits : Fits t n) {named b p q q' x s}
    (h : symbol t named b p = .ok (x, q)) (k : symbolEntry n b p = .ok (s, q')) : q = q' ∧ Shows n x.row s ∧ Bound x.row.kind x.row.flags := by
  unfold symbol at h
  unfold symbolEntry at k
  obtain ⟨kind, r, a, h⟩ := get_bind.1 h
  obtain ⟨flags, r', c, h⟩ := get_bind.1 h
  obtain ⟨_, _, a', k⟩ := get_bind.1 k
  cases a.symm.trans a'
  obtain ⟨_, _, c', k⟩ := get_bind.1 k
  cases c.symm.trans c'
  obtain ⟨fixed, h⟩ := get_check.1 h
  obtain ⟨_, h⟩ := get_check.1 h
  obtain ⟨y, r2, main, h⟩ := get_bind.1 h
  obtain ⟨shown, h⟩ := get_check.1 h
  obtain ⟨_, h⟩ := get_check.1 h
  obtain ⟨rfl, rfl⟩ := get_pure.1 h
  obtain ⟨ordinary, k⟩ := get_check.1 k
  have ordinary : flags &&& 3 ≠ 3 := by simp at ordinary; exact ordinary.2
  have variable_ : flags.testBit 9 = true → y.row.kind = .data := by
    intro nine
    simp only [nine, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at fixed
    obtain ⟨_, rfl⟩ := fixed
    exact body_data main
  rw [body_flags main]
  refine (fun h => ⟨h.1, h.2, ordinary, fun u l => by simp [u, l] at shown, variable_⟩ : _ ∧ _ → _) ?_
  rcases body_kinds main with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [show n.func = importsIn n.module .func from congrArg Numbered.func fits.made,
    show n.global = importsIn n.module .global from congrArg Numbered.global fits.made,
    show n.tag = importsIn n.module .tag from congrArg Numbered.tag fits.made,
    show n.table = importsIn n.module .table from congrArg Numbered.table fits.made] at k
  · exact indexed_agree fits (space := .func) rfl main k
  · obtain ⟨_, _, name, k⟩ := get_bind.1 k
    exact data_agree main name k ordinary
  · exact indexed_agree fits (space := .global) rfl main k
  · obtain ⟨own, k⟩ := get_check.1 k
    have defined : flags.testBit 4 = false := by
      simp only [beq_iff_eq] at own
      simpa [own] using shown
    exact section_agree defined main k
  · exact indexed_agree fits (space := .tag) rfl main k
  · exact indexed_agree fits (space := .table) rfl main k

/-- Two lists have as many rows, and each pair is related. -/
def Rows (n : Numbered) (xs : List Read) (ss : List Symbol) : Prop :=
  xs.length = ss.length ∧ ∀ (i : Nat) x s, xs[i]? = some x → ss[i]? = some s → Shows n x.row s ∧ Bound x.row.kind x.row.flags

private theorem Rows.snoc {n xs ss x s} (h : Rows n xs ss) (last : Shows n x.row s ∧ Bound x.row.kind x.row.flags) : Rows n (xs ++ [x]) (ss ++ [s]) := by
  refine ⟨by simp [h.1], fun i y z hy hz => ?_⟩
  rcases Nat.lt_trichotomy i xs.length with lt | rfl | gt
  · rw [List.getElem?_append_left lt] at hy
    rw [List.getElem?_append_left (h.1 ▸ lt)] at hz
    exact h.2 i y z hy hz
  · rw [List.getElem?_concat_length] at hy
    rw [h.1, List.getElem?_concat_length] at hz
    cases hy; cases hz; exact last
  · rw [List.getElem?_eq_none (by simp; omega)] at hy
    cases hy

private theorem symbols_run {t : Tables} {n : Numbered} (fits : Fits t n) {b : ByteArray} {count : Nat} {found : List Read} {syms : Array Symbol}
    (before : Rows n found syms.toList) {p q q' xs ss}
    (h : symbols t count found b p = .ok (xs, q)) (k : (symbolEntry n).many count syms b p = .ok (ss, q')) :
    q = q' ∧ Rows n xs ss.toList := by
  induction count generalizing found syms p with
  | zero =>
    obtain ⟨rfl, rfl⟩ := get_pure.1 h
    obtain ⟨rfl, rfl⟩ := get_pure.1 k
    exact ⟨rfl, before⟩
  | succ count ih =>
    obtain ⟨x, r, a, h⟩ := get_bind.1 h
    obtain ⟨s, r', c, k⟩ := get_bind.1 k
    obtain ⟨rfl, shows⟩ := symbol_agree fits a c
    exact ih (by rw [Array.toList_push]; exact before.snoc shows) h k

/-- **What both linkers accept of a symbol table, they read alike**, and it ends at the same place. -/
theorem symbols_agree {t : Tables} {n : Numbered} (fits : Fits t n) {b : ByteArray} {p q q' xs ss}
    (h : table t b p = .ok (xs, q)) (k : vec (symbolEntry n) b p = .ok (ss, q')) :
    q = q' ∧ Rows n xs ss.toList := by
  obtain ⟨count, r, a, h⟩ := get_bind.1 h
  obtain ⟨_, _, a', k⟩ := get_bind.1 k
  cases a.symm.trans a'
  exact symbols_run fits ⟨rfl, by simp⟩ h k

end WasmLink.Parse
