import WasmLinkParse

/-! How Bald reads relocations, and that the Lean linker reads the same.

A `reloc.*` section names another section and lists fields in its contents. Both linkers give each field to the function body, data
segment or custom section that it lies in. They search for it in different ways, so `Item.share` says what an item gets without a search:
the fields that lie in it, in order, with offsets from its start. -/
namespace WasmLink.Parse
open CoreLink

/-- Something in the contents of a section that fields can lie in. -/
structure Item where
  start : Nat
  size : Nat
  deriving Repr, DecidableEq

/-- The bytes of a field. -/
def width (kind : Nat) : Nat := (rule kind).elim 0 (·.field.width)

def Item.holds (i : Item) (f : Fixup) : Bool := decide (i.start ≤ f.offset ∧ f.offset+width f.kind ≤ i.start+i.size)

def Item.share (i : Item) (fields : List Fixup) : List Fixup :=
  (fields.filter i.holds).map fun f => { f with offset := f.offset-i.start }

/-- Each item ends before the next begins. -/
def Apart (items : List Item) : Prop := items.Pairwise fun a b => a.start+a.size ≤ b.start

theorem width_pos {kind : Nat} {r : Rule} (h : rule kind = some r) : 0 < width kind := by
  simp only [width, h, Option.elim_some, Field.width]
  split <;> decide

/-- A field lies in one item at most. -/
theorem Apart.alone {items : List Item} (apart : Apart items) {f : Fixup} (known : 0 < width f.kind) {i j : Nat} {a b : Item}
    (ha : items[i]? = some a) (hb : items[j]? = some b) (ia : a.holds f = true) (ib : b.holds f = true) : i = j := by
  obtain ⟨li, rfl⟩ := List.getElem?_eq_some_iff.1 ha
  obtain ⟨lj, rfl⟩ := List.getElem?_eq_some_iff.1 hb
  simp only [Item.holds, decide_eq_true_eq] at ia ib
  rcases Nat.lt_trichotomy i j with lt | eq | gt
  · have := List.pairwise_iff_getElem.1 apart i j li lj lt; omega
  · exact eq
  · have := List.pairwise_iff_getElem.1 apart j i lj li gt; omega

/-! ## One relocation -/

/-- The number that is added to the target, which most kinds have. -/
def addend (r : Rule) : Get Int := if r.adds then (Codec.signed r.field.bits).get else pure 0

/-- One relocation. `symbols` has the kind of each symbol of the file, which has `types` types. -/
def reloc (symbols : List SymbolKind) (types : Nat) : Get Fixup := do
  let kind := (← Get.byte).toNat
  match rule kind with
  | none => .fail "unsupported WebAssembly relocation"
  | some r => do
    let offset ← Codec.u32.get
    let index ← Codec.u32.get
    let addend ← addend r
    Get.check (if r.accepts none then decide (index < types) else (symbols[index]?).any fun s => r.accepts (some s)) "invalid relocation target"
    return { offset, kind, target := if r.accepts none then .type index else .symbol index, addend }

theorem reloc_agree {symbols types b p q q' f g} (h : reloc symbols types b p = .ok (f, q)) (k : relocEntry b p = .ok (g, q')) :
    q = q' ∧ f = g ∧ (rule f.kind).isSome = true := by
  unfold reloc at h
  unfold relocEntry at k
  obtain ⟨kind, r, a, h⟩ := get_bind.1 h
  obtain ⟨_, _, a', k⟩ := get_bind.1 k
  cases a.symm.trans a'
  cases known : rule kind.toNat with
  | none => simp only [known] at h; exact absurd h get_fail
  | some row =>
    simp only [known] at h k
    obtain ⟨offset, _, c, h⟩ := get_bind.1 h
    obtain ⟨_, _, c', k⟩ := get_bind.1 k
    cases c.symm.trans c'
    obtain ⟨index, _, d, h⟩ := get_bind.1 h
    obtain ⟨_, _, d', k⟩ := get_bind.1 k
    cases d.symm.trans d'
    by_cases adds : row.adds = true
    · simp only [addend, adds, ite_true] at h k
      obtain ⟨addend, _, e, h⟩ := get_bind.1 h
      obtain ⟨_, _, e', k⟩ := get_bind.1 k
      cases e.symm.trans e'
      obtain ⟨_, h⟩ := get_check.1 h
      obtain ⟨rfl, rfl⟩ := get_pure.1 h
      obtain ⟨rfl, rfl⟩ := get_pure.1 k
      exact ⟨rfl, rfl, by simp [known]⟩
    · simp only [addend, adds, Bool.false_eq_true, ite_false] at h k
      obtain ⟨_, _, e, h⟩ := get_bind.1 h
      obtain ⟨rfl, rfl⟩ := get_pure.1 e
      obtain ⟨_, _, e, k⟩ := get_bind.1 k
      obtain ⟨rfl, rfl⟩ := get_pure.1 e
      obtain ⟨_, h⟩ := get_check.1 h
      obtain ⟨rfl, rfl⟩ := get_pure.1 h
      obtain ⟨rfl, rfl⟩ := get_pure.1 k
      exact ⟨rfl, rfl, by simp [known]⟩

/-- `n` relocations. -/
def relocs (symbols : List SymbolKind) (types : Nat) : Nat → List Fixup → Get (List Fixup)
  | 0, found => pure found
  | n+1, found => do relocs symbols types n (found ++ [← reloc symbols types])

/-- A list of relocations with its count. -/
def list (symbols : List SymbolKind) (types : Nat) : Get (List Fixup) := do relocs symbols types (← Codec.u32.get) []

private theorem relocs_run {symbols types} {b : ByteArray} {count : Nat} {found : Array Fixup} {p q q' xs ys}
    (known : ∀ f ∈ found, (rule f.kind).isSome = true)
    (h : relocs symbols types count found.toList b p = .ok (xs, q)) (k : relocEntry.many count found b p = .ok (ys, q')) :
    q = q' ∧ xs = ys.toList ∧ ∀ f ∈ xs, (rule f.kind).isSome = true := by
  induction count generalizing found p with
  | zero =>
    obtain ⟨rfl, rfl⟩ := get_pure.1 h
    obtain ⟨rfl, rfl⟩ := get_pure.1 k
    exact ⟨rfl, rfl, by simpa using known⟩
  | succ count ih =>
    obtain ⟨f, r, a, h⟩ := get_bind.1 h
    obtain ⟨g, r', c, k⟩ := get_bind.1 k
    obtain ⟨rfl, rfl, one⟩ := reloc_agree a c
    refine ih (found := found.push f) ?_ (by simpa using h) k
    intro x hx
    rcases Array.mem_push.1 hx with hx | rfl
    · exact known x hx
    · exact one

theorem list_agree {symbols types} {b : ByteArray} {p q q' xs ys}
    (h : list symbols types b p = .ok (xs, q)) (k : vec relocEntry b p = .ok (ys, q')) :
    q = q' ∧ xs = ys.toList ∧ ∀ f ∈ xs, (rule f.kind).isSome = true := by
  obtain ⟨count, r, a, h⟩ := get_bind.1 h
  obtain ⟨_, _, a', k⟩ := get_bind.1 k
  cases a.symm.trans a'
  exact relocs_run (found := #[]) (by simp) h k

/-! ## Items -/

theorem Fields.inside {file : ObjectFile} {size p : Nat} {fs : List Fixup} (h : Fields file size p fs) :
    ∀ f ∈ fs, f.offset+width f.kind ≤ size := by
  induction fs generalizing p with
  | nil => simp
  | cons f fs ih =>
    obtain ⟨r, known, _, le, _, rest⟩ := h
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · simpa [width, known] using le
    · exact ih rest x hx

/-- One step of `divide`. -/
private theorem divide_step {starts : Array Nat} {found next : Array (Array Fixup)} {f : Fixup}
    (h : (do let i := lastStart starts f.offset (starts.size.log2+2) 0 starts.size
             match starts[i]? with
             | none => .error s!"relocation at {f.offset} is outside the section's items"
             | some start =>
               require (start ≤ f.offset) s!"relocation at {f.offset} is outside the section's items"
               return found.modify i (·.push { f with offset := f.offset-start }) : Result (Array (Array Fixup))) = .ok next) :
    ∃ i start, starts[i]? = some start ∧ start ≤ f.offset ∧ next = found.modify i (·.push { f with offset := f.offset-start }) := by
  simp only at h
  split at h
  · cases h
  · rename_i start at_
    obtain ⟨_, le, h⟩ := bind_ok.1 h
    cases h
    exact ⟨_, start, at_, by simpa using require_ok.1 le, rfl⟩

private theorem divide_run {items : List Item} (apart : Apart items) {fs : List Fixup} (known : ∀ f ∈ fs, (rule f.kind).isSome = true)
    {starts : Array Nat} (same : starts.toList = items.map (·.start)) {found all : Array (Array Fixup)} (size : found.size = starts.size)
    (h : fs.foldlM (init := found) (fun found f => do
        let i := lastStart starts f.offset (starts.size.log2+2) 0 starts.size
        match starts[i]? with
        | none => .error s!"relocation at {f.offset} is outside the section's items"
        | some start =>
          require (start ≤ f.offset) s!"relocation at {f.offset} is outside the section's items"
          return found.modify i (·.push { f with offset := f.offset-start })) = Except.ok all) :
    all.size = starts.size ∧ ((∀ (i : Nat) (item : Item) xs, items[i]? = some item → all[i]? = some xs → ∀ f ∈ xs, f.offset+width f.kind ≤ item.size) →
      ∀ (i : Nat) item before, items[i]? = some item → found[i]? = some before →
        ∃ xs, all[i]? = some xs ∧ xs.toList = before.toList ++ item.share fs) ∧
    ((∀ (i : Nat) (item : Item) xs, items[i]? = some item → all[i]? = some xs → ∀ f ∈ xs, f.offset+width f.kind ≤ item.size) →
      ∀ f ∈ fs, ∃ item ∈ items, item.holds f = true) := by
  induction fs generalizing found with
  | nil =>
    cases h
    exact ⟨size, fun _ i item before _ at_ => ⟨before, at_, by simp [Item.share]⟩, by simp⟩
  | cons f fs ih =>
    rw [List.foldlM_cons] at h
    obtain ⟨next, step, h⟩ := bind_ok.1 h
    obtain ⟨j, start, atj, le, rfl⟩ := divide_step step
    obtain ⟨len, rest, others⟩ := ih (fun x hx => known x (.tail _ hx)) (by simpa using size) h
    have pos : 0 < width f.kind := by
      obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 (known f (.head _))
      exact width_pos hr
    have lj : j < items.length := by
      have := (Array.getElem?_eq_some_iff.1 atj).1
      have := congrArg List.length same
      simp at this; omega
    have startj : items[j].start = start := by
      have : (items.map (·.start))[j]? = some start := by rw [← same]; simpa using atj
      simpa [lj] using this
    -- The field is in item `j`, as it still is at the end.
    have held (inside : ∀ (i : Nat) (item : Item) xs, items[i]? = some item → all[i]? = some xs → ∀ f ∈ xs, f.offset+width f.kind ≤ item.size) :
        items[j].holds f = true := by
      have ljf : j < found.size := by have := (Array.getElem?_eq_some_iff.1 atj).1; omega
      obtain ⟨xs, atx, whole⟩ := rest inside j items[j] (found[j].push { f with offset := f.offset-start })
        (List.getElem?_eq_getElem lj) (by rw [Array.getElem?_modify, ite_eq_left rfl, Array.getElem?_eq_getElem ljf]; rfl)
      have mem : ({ f with offset := f.offset-start } : Fixup) ∈ xs := by
        rw [← Array.mem_toList_iff, whole]; simp
      have := inside j items[j] xs (List.getElem?_eq_getElem lj) atx _ mem
      simp only [Item.holds, decide_eq_true_eq, startj]
      exact ⟨le, by simp only at this; omega⟩
    refine ⟨len, fun inside i item before hi hb => ?_, fun inside g mem => ?_⟩
    rotate_left
    · rcases List.mem_cons.1 mem with rfl | mem
      · exact ⟨_, List.getElem_mem lj, held inside⟩
      · exact others inside g mem
    have held := held inside
    by_cases e : i = j
    · subst e
      have : item = items[i] := by simpa [lj] using hi.symm
      subst this
      obtain ⟨xs, atx, whole⟩ := rest inside i items[i] (before.push { f with offset := f.offset-start }) hi
        (by simp [Array.getElem?_modify, hb])
      refine ⟨xs, atx, ?_⟩
      rw [whole]
      simp [Item.share, held, startj]
    · obtain ⟨xs, atx, whole⟩ := rest inside i item before hi (by rw [Array.getElem?_modify]; simp [Ne.symm e, hb])
      refine ⟨xs, atx, ?_⟩
      have out : item.holds f = false := by
        cases b : item.holds f with
        | false => rfl
        | true => exact absurd (apart.alone pos hi (List.getElem?_eq_getElem lj) b held) e
      rw [whole]
      simp [Item.share, out]

/-- **The Lean linker gives each item the fields that lie in it**, in every file that it accepts. -/
theorem divide_share {items : List Item} (apart : Apart items) {fs : Array Fixup} (known : ∀ f ∈ fs, (rule f.kind).isSome = true)
    {starts : Array Nat} (same : starts.toList = items.map (·.start)) {all : Array (Array Fixup)} (h : divide starts fs = .ok all)
    (inside : ∀ (i : Nat) (item : Item) xs, items[i]? = some item → all[i]? = some xs → ∀ f ∈ xs, f.offset+width f.kind ≤ item.size) :
    all.toList = (items.map (·.share fs.toList)).map List.toArray ∧ ∀ f ∈ fs.toList, ∃ item ∈ items, item.holds f = true := by
  unfold divide at h
  rw [← Array.foldlM_toList] at h
  obtain ⟨size, each, held⟩ := divide_run apart (by simpa using known) same (by simp) h
  have count : starts.size = items.length := by simpa using congrArg List.length same
  refine ⟨?_, held inside⟩
  apply List.ext_getElem?
  intro i
  by_cases lt : i < items.length
  · obtain ⟨xs, atx, whole⟩ := each inside i items[i] #[] (List.getElem?_eq_getElem lt) (by simp [count, lt])
    rw [Array.getElem?_toList, atx]
    simp only [List.getElem?_map, List.getElem?_eq_getElem lt, Option.map_some]
    rw [← Array.toArray_toList (xs := xs), whole]
    simp
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

/-! ## The fields of a section -/

/-- A function body, segment or custom section as Bald holds it. -/
structure Chunk where
  /-- In the contents of its section. -/
  start : Nat
  bytes : ByteArray

def Chunk.item (c : Chunk) : Item := ⟨c.start, c.bytes.size⟩

/-- A field for a LEB128 number has the longest spelling. `f` counts from the start of `bytes`. -/
def padded (bytes : ByteArray) (offset width : Nat) : Bool :=
  !(width == 5 || width == 10) ||
    ((List.range (width-1)).all fun i => (bytes[offset+i]?).any (128 ≤ ·.toNat)) && (bytes[offset+(width-1)]?).any (·.toNat < 128)

/-- The chunk that a field lies in. -/
def home (chunks : List Chunk) (f : Fixup) : Nat := chunks.findIdx (·.item.holds f)

/-- What Bald asks of the place of a field. -/
def settled (chunks : List Chunk) (f : Fixup) : Bool :=
  (chunks[home chunks f]?).any fun c => padded c.bytes (f.offset-c.start) (width f.kind)

/-- One relocation of a section with these contents. Bald keeps addends in 32 bits first, and reads the file again if one does not fit:
`fits` says which ones do. -/
def field (symbols : List SymbolKind) (types : Nat) (chunks : List Chunk) (fits : Int → Bool) : Get Fixup := do
  let f ← reloc symbols types
  Get.check (settled chunks f) "misplaced relocation"
  Get.check (fits f.addend) "wide addend"
  return f

def fields (symbols : List SymbolKind) (types : Nat) (chunks : List Chunk) (fits : Int → Bool) : Nat → List Fixup → Get (List Fixup)
  | 0, found => pure found
  | n+1, found => do fields symbols types chunks fits n (found ++ [← field symbols types chunks fits])

/-- All relocations of a section. -/
def fieldList (symbols : List SymbolKind) (types : Nat) (chunks : List Chunk) (fits : Int → Bool) : Get (List Fixup) := do
  fields symbols types chunks fits (← Codec.u32.get) []

theorem home_holds {chunks : List Chunk} {f : Fixup} (h : settled chunks f = true) :
    ∃ c, chunks[home chunks f]? = some c ∧ c.item.holds f = true := by
  unfold settled at h
  cases at_ : chunks[home chunks f]? with
  | none => rw [at_] at h; cases h
  | some c =>
    obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 at_
    exact ⟨_, rfl, List.findIdx_getElem (w := lt)⟩

private theorem fields_run {symbols types chunks fits} {b : ByteArray} {count : Nat} {found : List Fixup} {p q xs}
    (before : ∀ f ∈ found, settled chunks f = true) (h : fields symbols types chunks fits count found b p = .ok (xs, q)) :
    relocs symbols types count found b p = .ok (xs, q) ∧ ∀ f ∈ xs, settled chunks f = true := by
  induction count generalizing found p with
  | zero =>
    obtain ⟨rfl, rfl⟩ := get_pure.1 h
    exact ⟨rfl, before⟩
  | succ count ih =>
    obtain ⟨f, r, a, h⟩ := get_bind.1 h
    obtain ⟨g, r', c, a⟩ := get_bind.1 a
    obtain ⟨good, a⟩ := get_check.1 a
    obtain ⟨_, a⟩ := get_check.1 a
    obtain ⟨rfl, rfl⟩ := get_pure.1 a
    obtain ⟨rest, all⟩ := ih (by intro x hx; rcases List.mem_append.1 hx with hx | hx
                                 · exact before x hx
                                 · cases List.mem_singleton.1 hx; exact good) h
    exact ⟨get_bind.2 ⟨g, r', c, rest⟩, all⟩

/-- Bald's fields are the relocations of the section, and each lies in a chunk. -/
theorem fieldList_list {symbols types chunks fits} {b : ByteArray} {p q xs} (h : fieldList symbols types chunks fits b p = .ok (xs, q)) :
    list symbols types b p = .ok (xs, q) ∧ ∀ f ∈ xs, settled chunks f = true := by
  obtain ⟨count, r, a, h⟩ := get_bind.1 h
  obtain ⟨rest, all⟩ := fields_run (by simp) h
  exact ⟨get_bind.2 ⟨count, r, a, rest⟩, all⟩

/-! ## Fields in order -/

/-- In order of their offsets. -/
def Increasing (fs : List Fixup) : Prop := fs.Pairwise (·.offset ≤ ·.offset)

/-- A field that comes later lies in the same chunk or a later one. -/
theorem home_mono {chunks : List Chunk} (apart : Apart (chunks.map (·.item))) {f g : Fixup} (hf : settled chunks f = true)
    (hg : settled chunks g = true) (known : 0 < width g.kind) (le : f.offset ≤ g.offset) : home chunks f ≤ home chunks g := by
  obtain ⟨c, hc, ic⟩ := home_holds hf
  obtain ⟨d, hd, id⟩ := home_holds hg
  refine Nat.le_of_not_lt fun lt => ?_
  obtain ⟨li, rfl⟩ := List.getElem?_eq_some_iff.1 hc
  obtain ⟨lj, rfl⟩ := List.getElem?_eq_some_iff.1 hd
  have := List.pairwise_iff_getElem.1 apart _ _ (by simpa using lj) (by simpa using li) lt
  simp only [List.getElem_map, Item.holds, decide_eq_true_eq] at this ic id
  omega

/-- In a list whose keys go up, those with one key stand together. -/
theorem together {α : Type} {xs : List α} {key : α → Nat} (up : xs.Pairwise (key · ≤ key ·)) (i : Nat) :
    xs.filter (key · == i) = (xs.drop (xs.countP (key · < i))).take (xs.countP (key · == i)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨first, rest⟩ := List.pairwise_cons.1 up
    have ih := ih rest
    rcases Nat.lt_trichotomy (key x) i with lt | rfl | gt
    · have ne : ¬ key x = i := by omega
      simp [lt, ne, ih]
    · have none : xs.countP (key · < key x) = 0 := List.countP_eq_zero.2 fun y hy => by have := first y hy; simp; omega
      rw [none] at ih
      simp [none, ih]
    · have none : xs.countP (key · == i) = 0 := List.countP_eq_zero.2 fun y hy => by have := first y hy; simp; omega
      have ne : ¬ key x = i := by omega
      have := List.countP_eq_zero.1 none
      simp only [List.filter_cons, List.countP_cons, none, beq_iff_eq, ne, ite_false, Nat.zero_add, List.take_zero]
      exact List.filter_eq_nil_iff.2 this

/-- A field with its offset from the start of its chunk. -/
def near (chunks : List Chunk) (f : Fixup) : Fixup := { f with offset := f.offset-((chunks[home chunks f]?).elim 0 (·.start)) }

/-- The chunk that holds a field is its home. -/
theorem home_of {chunks : List Chunk} (apart : Apart (chunks.map (·.item))) {f : Fixup} (known : 0 < width f.kind) {i : Nat} {c : Chunk}
    (at_ : chunks[i]? = some c) (holds : c.item.holds f = true) : home chunks f = i := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 at_
  have small : home chunks f < chunks.length := List.findIdx_lt_length.2 ⟨_, List.getElem_mem lt, holds⟩
  exact apart.alone known (a := chunks[home chunks f].item) (b := chunks[i].item) (by simp [small]) (by simp [lt])
    (List.findIdx_getElem (w := small)) holds

/-- The fields whose home a chunk is are its share. -/
theorem home_share {chunks : List Chunk} (apart : Apart (chunks.map (·.item))) {fs : List Fixup} (all : ∀ f ∈ fs, settled chunks f = true)
    (known : ∀ f ∈ fs, 0 < width f.kind) {i : Nat} {c : Chunk} (at_ : chunks[i]? = some c) :
    (fs.filter (home chunks · == i)).map (near chunks) = c.item.share fs := by
  have same : fs.filter (home chunks · == i) = fs.filter c.item.holds := by
    refine List.filter_congr fun f mem => ?_
    refine Bool.eq_iff_iff.2 ⟨fun h => ?_, fun h => by simp [home_of apart (known f mem) at_ h]⟩
    obtain ⟨d, hd, holds⟩ := home_holds (all f mem)
    rw [beq_iff_eq.1 h, at_] at hd
    cases hd; exact holds
  rw [Item.share, ← same]
  refine List.map_congr_left fun f mem => ?_
  have h := beq_iff_eq.1 (List.mem_filter.1 mem).2
  simp only [near, h, at_, Option.elim_some, Chunk.item]

/-! ## A relocation takes at least one byte -/

theorem byte_moves {b : ByteArray} {p x q} (h : Get.byte b p = .ok (x, q)) : p < b.size ∧ q = p+1 := by
  unfold Get.byte at h
  split at h
  · cases h; exact ⟨by assumption, rfl⟩
  · cases h

theorem unsigned_moves (bits : Nat) {b : ByteArray} {p x q} (h : getUnsigned bits b p = .ok (x, q)) : p ≤ q := by
  induction bits using Nat.strongRecOn generalizing p x q with
  | ind bits ih =>
    unfold getUnsigned at h
    obtain ⟨c, r, a, h⟩ := get_bind.1 h
    have := (byte_moves a).2
    split at h
    · obtain ⟨_, h⟩ := get_check.1 h
      obtain ⟨-, rfl⟩ := get_pure.1 h; omega
    · split at h
      · exact absurd h get_fail
      · obtain ⟨_, _, d, h⟩ := get_bind.1 h
        obtain ⟨-, rfl⟩ := get_pure.1 h
        have := ih _ (by omega) d; omega

theorem signed_moves (bits : Nat) {b : ByteArray} {p x q} (h : getSigned bits b p = .ok (x, q)) : p ≤ q := by
  induction bits using Nat.strongRecOn generalizing p x q with
  | ind bits ih =>
    unfold getSigned at h
    obtain ⟨c, r, a, h⟩ := get_bind.1 h
    have := (byte_moves a).2
    split at h
    · obtain ⟨_, h⟩ := get_check.1 h
      obtain ⟨-, rfl⟩ := get_pure.1 h; omega
    · split at h
      · exact absurd h get_fail
      · obtain ⟨_, _, d, h⟩ := get_bind.1 h
        obtain ⟨-, rfl⟩ := get_pure.1 h
        have := ih _ (by omega) d; omega

theorem addend_moves {r : Rule} {b : ByteArray} {p x q} (h : addend r b p = .ok (x, q)) : p ≤ q := by
  unfold addend at h
  split at h
  · exact signed_moves _ h
  · exact Nat.le_of_eq (get_pure.1 h).2

theorem reloc_moves {symbols types} {b : ByteArray} {p f q} (h : reloc symbols types b p = .ok (f, q)) : p < b.size ∧ p < q := by
  unfold reloc at h
  obtain ⟨kind, r, a, h⟩ := get_bind.1 h
  obtain ⟨small, rfl⟩ := byte_moves a
  refine ⟨small, ?_⟩
  cases known : rule kind.toNat with
  | none => simp only [known] at h; exact absurd h get_fail
  | some row =>
    simp only [known] at h
    obtain ⟨_, _, c, h⟩ := get_bind.1 h
    obtain ⟨_, _, d, h⟩ := get_bind.1 h
    obtain ⟨_, _, e, h⟩ := get_bind.1 h
    obtain ⟨_, h⟩ := get_check.1 h
    obtain ⟨-, same⟩ := get_pure.1 h
    have := unsigned_moves 32 c
    have := unsigned_moves 32 d
    have := addend_moves e
    omega

end WasmLink.Parse
