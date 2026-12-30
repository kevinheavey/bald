import PeLinkReadArchive

/-! What a successful read means: the object says what the file's headers
and symbol table say, and every reference inside it has something to refer
to. `sectionAt` and `rowAt` give the meaning of a header and of a symbol
table row. -/
namespace PeLink
open CoreLink

theorem label_ok {path : String} {x : Result α} {r : α} : label path x = .ok r ↔ x = .ok r := by
  cases x <;> simp [label, Except.mapError]

theorem pure_ok {a r : α} : (pure a : Result α) = .ok r ↔ a = r := by
  simp [pure, Except.pure]

theorem list_mapM_ok {f : α → Result β} : ∀ {xs : List α} {ys : List β}, xs.mapM f = .ok ys →
    ys.length = xs.length ∧ ∀ (i : Nat) (x : α), xs[i]? = some x → ∃ y, ys[i]? = some y ∧ f x = .ok y
  | [], ys, h => by
    rw [List.mapM_nil, pure_ok] at h
    subst h; simp
  | x :: xs, ys, h => by
    rw [List.mapM_cons, bind_ok] at h
    obtain ⟨y, hy, h⟩ := h
    rw [bind_ok] at h
    obtain ⟨rest, hrest, h⟩ := h
    rw [pure_ok] at h
    subst h
    obtain ⟨size, each⟩ := list_mapM_ok hrest
    refine ⟨by simp [size], fun i a ha => ?_⟩
    cases i with
    | zero => simp at ha; subst ha; exact ⟨y, by simp, hy⟩
    | succ i => simpa using each i a (by simpa using ha)

theorem mapM_ok {f : α → Result β} {xs : Array α} {ys : Array β} (h : xs.mapM f = .ok ys) :
    ys.size = xs.size ∧ ∀ (i : Nat) (x : α), xs[i]? = some x → ∃ y, ys[i]? = some y ∧ f x = .ok y := by
  rw [Array.mapM_eq_mapM_toList] at h
  cases e : xs.toList.mapM f with
  | error _ => rw [e] at h; simp [Functor.map, Except.map] at h
  | ok l =>
    rw [e] at h
    simp only [Functor.map, Except.map, Except.ok.injEq] at h
    subst h
    simpa using list_mapM_ok e

theorem mapM_range {f : Nat → Result β} {n : Nat} {ys : Array β}
    (h : (Array.range n).mapM f = .ok ys) :
    ys.size = n ∧ ∀ i < n, ∃ y, ys[i]? = some y ∧ f i = .ok y := by
  obtain ⟨size, each⟩ := mapM_ok h
  exact ⟨by simpa using size, fun i hi => each i i (by simp [hi])⟩

theorem lookup_ok {rows : Array Row} {numbers : Array Nat} {place k : Nat}
    (h : symbolOf rows numbers place = .ok k) : ∃ r, rows[k]? = some r ∧ r.place = place := by
  simp only [symbolOf] at h
  split at h
  · rename_i found
    cases h
    simpa using found
  · cases h

/-- Every reference inside the object has something to refer to. -/
structure ObjectFile.Valid (o : ObjectFile) : Prop where
  stored : ∀ s ∈ o.sections, s.data.size ≤ s.size
  fixups : ∀ s ∈ o.sections, ∀ f ∈ s.fixups, f.target < o.symbols.size ∧ f.offset ≤ s.data.size
  leaders : ∀ s ∈ o.sections, ∀ c, s.comdat = some c → ∀ k, c.leader = some k → k < o.symbols.size
  parents : ∀ s ∈ o.sections, ∀ c, s.comdat = some c → ∀ i, c.selection = .associative i →
    i < o.sections.size
  locations : ∀ s ∈ o.symbols, ∀ i, s.location = .inside i → i < o.sections.size
  fallbacks : ∀ s ∈ o.symbols, ∀ w, s.weak = some w → w.fallback < o.symbols.size

theorem valid_of_check {o : ObjectFile} (h : o.check = true) : o.Valid := by
  simp only [ObjectFile.check, Bool.and_eq_true, Array.all_eq_true_iff_forall_mem,
    decide_eq_true_eq] at h
  obtain ⟨sections, symbols⟩ := h
  constructor
  · intro s hs; exact (sections s hs).1.1
  · intro s hs f hf; exact (sections s hs).2 f hf
  · intro s hs c hc k hk
    have fits := (sections s hs).1.2
    simp only [hc, Option.all_some, Comdat.fits, hk, Bool.and_eq_true, decide_eq_true_eq] at fits
    exact fits.1
  · intro s hs c hc i hi
    have fits := (sections s hs).1.2
    simp only [hc, Option.all_some, Comdat.fits, hi, Bool.and_eq_true, decide_eq_true_eq] at fits
    exact fits.2
  · intro s hs i hi
    have place := (symbols s hs).2
    simpa [hi] using place
  · intro s hs w hw
    have weak := (symbols s hs).1
    simpa [hw] using weak

/-- `t` is `s` with its references renumbered from rows to symbols, and its
COMDAT group filled in. -/
structure Renumbered (rows : Array Row) (s t : Section) : Prop where
  same : t = { s with fixups := t.fixups, comdat := t.comdat }
  count : t.fixups.size = s.fixups.size
  fixups : ∀ (j : Nat) (f : Fixup), s.fixups[j]? = some f → ∃ (k : Nat) (r : Row),
    t.fixups[j]? = some { f with target := k } ∧ rows[k]? = some r ∧ r.place = f.target

/-- What symbol `s` keeps of row `r`. -/
structure Describes (h : Header) (r : Row) (s : Symbol) : Prop where
  name : s.name = r.name
  storage : s.storage = r.storage
  value : r.declares = false → s.value = r.value
  location : ∃ slot, locate h slot r = .ok s.location

/-- The object says what the file says. -/
structure ObjectFile.Reads (o : ObjectFile) (b : ByteArray) (h : Header) (rows : Array Row) : Prop where
  header : header b = .ok h
  table : rowsFrom b h 0 (Array.mkEmpty h.rows) = .ok rows
  machine : o.machine = h.machine
  /-- Sections beyond those with headers come from declaring symbols. -/
  sections : ∀ i < h.sections, ∃ s t,
    sectionAt b h i = .ok s ∧ o.sections[i]? = some t ∧ Renumbered rows s t
  extra : ∀ i, h.sections ≤ i → ∀ t, o.sections[i]? = some t → ∃ r ∈ rows, r.declares ∧ t = declared r
  count : o.symbols.size = rows.size
  symbols : ∀ (k : Nat) (r : Row), rows[k]? = some r → ∃ s, o.symbols[k]? = some s ∧ Describes h r s
  /-- The last absolute `@feat.00` says it. -/
  features : o.features = rows.foldl (fun v r => if r.sect == -1 && r.name == "@feat.00" then r.value else v) 0
  handlers : ∃ headed, handlersOf headed rows (numbering h rows) = .ok o.handlers ∧ headed.size = h.sections ∧
    ∀ (i : Nat) (t : Section), headed[i]? = some t → o.sections[i]? = some t

theorem finishSection_ok {found : Array Section} {rows : Array Row} {numbers : Array Nat}
    {comdats : Array (Option Comdat)} {i : Nat} {s t : Section} (hs : found[i]? = some s)
    (h : finishSection found rows numbers comdats i = .ok t) : Renumbered rows s t := by
  have get : found[i]! = s := by simp [getElem!_def, hs]
  simp only [finishSection, get, label_ok, bind_ok, pure_ok] at h
  obtain ⟨fixups, each, rfl⟩ := h
  obtain ⟨size, each⟩ := mapM_ok each
  refine ⟨rfl, size, fun j f hf => ?_⟩
  obtain ⟨g, hg, step⟩ := each j f hf
  simp only [bind_ok, pure_ok] at step
  obtain ⟨k, hk, rfl⟩ := step
  obtain ⟨r, hr, place⟩ := lookup_ok hk
  exact ⟨k, r, hg, hr, place⟩

theorem symbolAt_ok {b : ByteArray} {h : Header} {rows : Array Row} {numbers slots : Array Nat}
    {k : Nat} {r : Row} {s : Symbol} (hr : rows[k]? = some r)
    (ok : symbolAt b h rows numbers slots k = .ok s) : Describes h r s := by
  have get : rows[k]! = r := by simp [getElem!_def, hr]
  simp only [symbolAt, get, label_ok] at ok
  split at ok <;> simp only [bind_ok, pure_ok, require_ok] at ok
  · obtain ⟨_, -, _, -, _, -, _, -, _, -, location, place, rfl⟩ := ok
    exact ⟨rfl, rfl, fun no => by simp [no], _, place⟩
  · obtain ⟨_, -, location, place, rfl⟩ := ok
    exact ⟨rfl, rfl, fun no => by simp [no], _, place⟩

theorem readObject_ok {path : String} {b : ByteArray} {o : ObjectFile}
    (ok : readObject path b = .ok o) : o.path = path ∧ o.Valid ∧ ∃ h rows, o.Reads b h rows := by
  simp only [readObject, bind_ok, pure_ok, require_ok] at ok
  obtain ⟨h, header, found, hfound, rows, table, comdats, -, symbols, hsymbols, sections, hsections,
    _, listed, _, check, rfl⟩ := ok
  obtain ⟨-, found⟩ := mapM_range hfound
  obtain ⟨count, symbols⟩ := mapM_range hsymbols
  obtain ⟨size, sections⟩ := mapM_range hsections
  refine ⟨rfl, valid_of_check check, h, rows, header, table, rfl, ?_, ?_, count, ?_, rfl, _, listed, size, fun i t ht => ?_⟩
  · intro i hi
    obtain ⟨s, hs, read⟩ := found i hi
    obtain ⟨t, ht, finish⟩ := sections i hi
    exact ⟨s, t, read, by rw [Array.getElem?_append, size, ite_eq_left hi, ht], finishSection_ok hs finish⟩
  · intro i hi t ht
    simp only [Array.getElem?_append, size, Nat.not_lt.mpr hi, ite_false] at ht
    obtain ⟨r, hr, rfl⟩ := Array.mem_map.mp (Array.mem_of_getElem? ht)
    obtain ⟨hr, yes⟩ := Array.mem_filter.mp hr
    exact ⟨r, hr, yes, rfl⟩
  · intro k r hr
    obtain ⟨s, hs, read⟩ := symbols k (Array.getElem?_eq_some_iff.mp hr).1
    exact ⟨s, hs, symbolAt_ok hr read⟩
  · rw [Array.getElem?_append_left (Array.getElem?_eq_some_iff.mp ht).1]
    exact ht

theorem field_ok {b : ByteArray} {p n v : Nat} (h : field b p n = .ok v) :
    p+n ≤ b.size ∧ v = Relr.Elf.number b p n := by
  unfold field at h
  split at h
  · cases h; exact ⟨by assumption, rfl⟩
  · cases h

/-- A section's contents are the bytes its header points to, or absent. -/
theorem sectionAt_data {b : ByteArray} {h : Header} {i : Nat} {s : Section}
    (ok : sectionAt b h i = .ok s) :
    let p := h.first+40*i
    let size := Relr.Elf.number b (p+16) 4
    let start := Relr.Elf.number b (p+20) 4
    let flags := Relr.Elf.number b (p+36) 4
    s.flags = withoutAlign flags ∧
    if hasFlag flags 0x80 ∨ start = 0 then s.data = .empty
    else start+size ≤ b.size ∧ s.size = size ∧ s.data = b.extract start (start+size) := by
  simp only [sectionAt, bind_ok, label_ok, require_ok] at ok
  obtain ⟨name, -, flags, hflags, _, -, _, -, raw, hraw, start, hstart, ok⟩ := ok
  obtain ⟨-, rfl⟩ := field_ok hflags
  obtain ⟨-, rfl⟩ := field_ok hraw
  obtain ⟨-, rfl⟩ := field_ok hstart
  split at ok <;> rename_i stored <;> simp only [bind_ok, pure_ok, require_ok] at ok <;>
    obtain ⟨data, hdata, extent, -, ⟨first, n⟩, -, _, -, fixups, -, align, -, rfl⟩ := ok <;>
    refine ⟨rfl, ?_⟩
  · rw [ite_eq_left (by simpa using stored)]
    exact hdata.symm
  · rw [ite_eq_right (by simpa using stored)]
    obtain ⟨fits, rfl⟩ := slice_ok hdata
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at stored
    exact ⟨fits, by simp [stored.1], rfl⟩

/-- A file that is not an archive becomes an object that says what it says,
or an import record. -/
theorem readMember_ok {path : String} {b : ByteArray} {i : Input} (ok : readMember path b = .ok i) :
    (∃ o, i = .object o ∧ o.path = path ∧ o.Valid ∧ ∃ h rows, o.Reads b h rows) ∨
    (∃ f, i = .import f ∧ readImport path b = .ok f) := by
  simp only [readMember, label_ok] at ok
  split at ok <;> simp only [bind_ok, pure_ok] at ok <;> obtain ⟨x, hx, rfl⟩ := ok
  · exact .inr ⟨x, rfl, hx⟩
  · exact .inl ⟨x, rfl, readObject_ok hx⟩

/-- An archive gives one input for each member, in order.
`CoreLink.Archive.read_exact` says what the members are. -/
theorem readMembers_ok {members : Array Member} {inputs : Array Input}
    (ok : readMembers members = .ok inputs) : inputs.size = members.size ∧
    ∀ (k : Nat) (m : Member), members[k]? = some m → ∃ i, inputs[k]? = some i ∧
      match foreign m.data with
      | some reason => i = .other m.path reason
      | none => readMember m.path m.data = .ok i := by
  obtain ⟨size, each⟩ := mapM_ok ok
  refine ⟨size, fun k m hm => ?_⟩
  obtain ⟨i, hi, read⟩ := each k m hm
  refine ⟨i, hi, ?_⟩
  cases hf : foreign m.data <;> simp only [hf] at read ⊢
  · exact read
  · cases read; rfl

end PeLink
