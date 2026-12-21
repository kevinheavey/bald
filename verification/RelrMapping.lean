import Std

/-!
ELF64 program header translation. The existing image looks up *one byte*
in the first file-backed PT_LOAD, with a saturating exclusive end.
A separate certificate checks the stronger assumptions needed to read or
write multiple bytes at that offset and to compare them with loader memory.
-/

namespace Relr.Mapping

structure Segment where
  kind : Nat
  offset : Nat
  vaddr : Nat
  filesz : Nat
  memsz : Nat
  deriving Repr, DecidableEq

def limit : Nat := 2^64 - 1

def hit (p : Nat) (s : Segment) : Bool :=
  decide (s.kind = 1 ∧ s.vaddr ≤ p ∧ p < min (s.vaddr + s.filesz) limit)

def translate (s : Segment) (p : Nat) := s.offset + (p - s.vaddr)

/-- Elf::offset_of on u64 inputs, with wrapping release arithmetic on
malformed offsets. All certified translations below are overflow-free. -/
def offsetOf (segments : List Segment) (p : Nat) : Option Nat :=
  (segments.find? (hit p)).map fun s => translate s p % (limit + 1)

/-- A load with zero file and memory extent maps no bytes. GNU strip
can leave its offset past the last byte. Keep the offset representable
even in this case. Every nonempty load, including BSS, still needs its
whole file span in bounds. -/
def well (fileSize : Nat) (s : Segment) : Bool :=
  decide (s.filesz ≤ s.memsz ∧ s.vaddr + s.memsz ≤ limit ∧
    (s.offset + s.filesz ≤ fileSize ∨ (s.memsz = 0 ∧ s.offset < 2^64)) ∧ fileSize ≤ limit)

/-- A BSS-only PT_LOAD has no file bytes. Its p_offset can point into
a different segment, as in GNU ld images with a non-page-aligned BSS. -/
abbrev SeparateFiles (s t : Segment) :=
  (s.offset + s.filesz ≤ t.offset ∨ t.offset + t.filesz ≤ s.offset) ∨
    s.filesz = 0 ∨ t.filesz = 0

theorem SeparateFiles.swap {s t} (h : SeparateFiles s t) : SeparateFiles t s :=
  h.imp Or.symm Or.symm

/-- Equal headers may repeat. Distinct PT_LOADs must have separated
memory spans and file spans. The virtual test includes zero-fill tails. -/
def layoutOk (segments : List Segment) (fileSize : Nat) : Bool :=
  segments.all fun s => s.kind != 1 || (well fileSize s && segments.all fun t =>
    decide (t.kind ≠ 1 ∨ s = t ∨
      ((s.vaddr + s.memsz ≤ t.vaddr ∨ t.vaddr + t.memsz ≤ s.vaddr) ∧
       (SeparateFiles s t))))

/-- Check that the first matching segment contains the whole field.
Even the empty table needs its starting address to map. -/
def mapRange (segments : List Segment) (fileSize p len : Nat) : Option Nat := do
  let s ← segments.find? (hit p)
  if well fileSize s ∧ p + len ≤ s.vaddr + s.filesz then
    some (translate s p)
  else none

variable {segments : List Segment} {fileSize p q n m a b : Nat} {s t : Segment}

theorem offsetOf_first :
    offsetOf segments p = some a ↔
      ∃ pre s post, segments = pre ++ s :: post ∧ (∀ x ∈ pre, hit p x = false) ∧
        s.kind = 1 ∧ s.vaddr ≤ p ∧ p < s.vaddr + s.filesz ∧ p < limit ∧
        translate s p % (limit + 1) = a := by
  constructor
  · unfold offsetOf
    cases h : segments.find? (hit p) with
    | none => simp
    | some s =>
      obtain ⟨ok, pre, post, eq, prior⟩ := List.find?_eq_some_iff_append.mp h
      simp only [hit, decide_eq_true_eq, Nat.lt_min] at ok
      simp only [Bool.not_eq_true'] at prior
      intro e
      exact ⟨pre, s, post, eq, prior, ok.1, ok.2.1, ok.2.2.1, ok.2.2.2, Option.some.inj e⟩
  · rintro ⟨pre, s, post, eq, prior, load, lo, hi, fit, tag⟩
    have f : segments.find? (hit p) = some s := by
      apply List.find?_eq_some_iff_append.mpr
      exact ⟨by simp [hit, Nat.lt_min, load, lo, hi, fit], pre, post, eq, by simpa using prior⟩
    simp [offsetOf, f, tag]

theorem offsetOf_none :
    offsetOf segments p = none ↔ ∀ s ∈ segments, ¬ hit p s = true := by
  simp [offsetOf, List.find?_eq_none]

theorem offsetOf_append (pre suffix : List Segment) (p : Nat) :
    offsetOf (pre ++ suffix) p = (offsetOf pre p).or (offsetOf suffix p) := by
  unfold offsetOf
  rw [List.find?_append]
  cases pre.find? (hit p) <;> rfl

private theorem well_of_layout (ok : layoutOk segments fileSize) (mem : s ∈ segments)
    (load : s.kind = 1) : well fileSize s := by
  have row := List.all_eq_true.mp ok s mem
  simp [load] at row
  exact row.1

private theorem apart (ok : layoutOk segments fileSize)
    (sm : s ∈ segments) (tm : t ∈ segments) (sl : s.kind = 1) (tl : t.kind = 1) (ne : s ≠ t) :
    (s.vaddr + s.memsz ≤ t.vaddr ∨ t.vaddr + t.memsz ≤ s.vaddr) ∧
    (SeparateFiles s t) := by
  have row := List.all_eq_true.mp ok s sm
  simp only [sl, bne_self_eq_false, Bool.false_or, Bool.and_eq_true] at row
  have e := List.all_eq_true.mp row.2 t tm
  simpa [tl, ne] using e

theorem mapRange_spec :
    mapRange segments fileSize p n = some a ↔
      ∃ s, segments.find? (hit p) = some s ∧ well fileSize s ∧
        p + n ≤ s.vaddr + s.filesz ∧ translate s p = a := by
  unfold mapRange
  cases segments.find? (hit p) <;> simp [and_assoc]

theorem mapRange_sound (h : mapRange segments fileSize p n = some a) :
    offsetOf segments p = some a ∧ a + n ≤ fileSize := by
  obtain ⟨s, sel, ok, fit, rfl⟩ := mapRange_spec.mp h
  have has := List.find?_some sel
  simp only [hit, well, decide_eq_true_eq] at ok has
  have space : translate s p + n ≤ fileSize := by unfold translate; omega
  exact ⟨by simp [offsetOf, sel, Nat.mod_eq_of_lt (show translate s p < limit + 1 by omega)], space⟩

theorem mapRange_disjoint (ok : layoutOk segments fileSize)
    (hp : mapRange segments fileSize p n = some a)
    (hq : mapRange segments fileSize q m = some b)
    (sep : p + n ≤ q ∨ q + m ≤ p) : a + n ≤ b ∨ b + m ≤ a := by
  obtain ⟨s, ps, _, pn, rfl⟩ := mapRange_spec.mp hp
  obtain ⟨t, qt, _, qm, rfl⟩ := mapRange_spec.mp hq
  have hs := List.find?_some ps
  have ht := List.find?_some qt
  simp only [hit, decide_eq_true_eq] at hs ht
  unfold translate
  by_cases eq : s = t
  · subst t; omega
  · have disjoint := (apart ok (List.mem_of_find?_eq_some ps)
      (List.mem_of_find?_eq_some qt) hs.1 ht.1 eq).2
    unfold SeparateFiles at disjoint
    omega


/-- Coverage of virtual memory includes the zero-filled tail. -/
def resident (p : Nat) (s : Segment) : Bool :=
  decide (s.kind = 1 ∧ s.vaddr ≤ p ∧ p < s.vaddr + s.memsz)

private theorem hit_resident (ok : layoutOk segments fileSize) (sm : s ∈ segments)
    (h : hit p s) : resident p s := by
  simp only [hit, Nat.lt_min, decide_eq_true_eq] at h
  have w := well_of_layout ok sm h.1
  simp only [well, resident, decide_eq_true_eq] at w ⊢
  omega

private theorem unique (ok : layoutOk segments fileSize) (sm : s ∈ segments)
    (tm : t ∈ segments) (hs : resident p s) (ht : resident p t) : s = t := by
  simp only [resident, decide_eq_true_eq] at hs ht
  by_cases eq : s = t
  · exact eq
  have d := (apart ok sm tm hs.1 ht.1 eq).1
  omega

private theorem select_unique (ok : layoutOk segments fileSize)
    {test : Segment → Bool} (inside : ∀ t ∈ segments, test t → resident p t)
    (sm : s ∈ segments) (hs : test s) : segments.find? test = some s := by
  cases h : segments.find? test with
  | none => exact False.elim (List.find?_eq_none.mp h s sm hs)
  | some t =>
    have tm := List.mem_of_find?_eq_some h
    exact congrArg some (unique ok tm sm (inside t tm (List.find?_some h)) (inside s sm hs))

/-- A virtual address has a unique containing load, including BSS. -/
theorem resident_selected (ok : layoutOk segments fileSize)
    (sm : s ∈ segments) (hs : resident p s) : segments.find? (resident p) = some s :=
  select_unique ok (fun _ _ h => h) sm hs

private theorem selected (ok : layoutOk segments fileSize)
    (sm : s ∈ segments) (hs : hit p s) : segments.find? (hit p) = some s :=
  select_unique ok (fun _ => hit_resident ok) sm hs

/-- When load segments are separated, any witness for the span and
translation suffices, regardless of the program header order. -/
theorem certified_iff (ok : layoutOk segments fileSize) :
    mapRange segments fileSize p n = some a ↔
    ∃ s ∈ segments, s.kind = 1 ∧ s.vaddr ≤ p ∧ p < s.vaddr + s.filesz ∧
      p + n ≤ s.vaddr + s.filesz ∧ translate s p = a := by
  rw [mapRange_spec]
  constructor
  · rintro ⟨s, sel, _, fit, rfl⟩
    have hs := List.find?_some sel
    simp only [hit, Nat.lt_min, decide_eq_true_eq] at hs
    exact ⟨s, List.mem_of_find?_eq_some sel, hs.1, hs.2.1, hs.2.2.1, fit, rfl⟩
  · rintro ⟨s, sm, load, lo, hi, fit, rfl⟩
    have w := well_of_layout ok sm load
    refine ⟨s, selected ok sm ?_, w, fit, rfl⟩
    simp only [well, hit, Nat.lt_min, decide_eq_true_eq] at w ⊢
    omega

theorem layout_ext {others : List Segment} (ok : layoutOk segments fileSize)
    (same : ∀ s, s ∈ segments ↔ s ∈ others) : layoutOk others fileSize := by
  simp only [layoutOk, List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, same] at ok ⊢
  exact ok

theorem mapRange_ext {others : List Segment} (ok : layoutOk segments fileSize)
    (same : ∀ s, s ∈ segments ↔ s ∈ others) (p len : Nat) :
    mapRange segments fileSize p len = mapRange others fileSize p len := by
  have obs (a : Nat) :
      mapRange segments fileSize p len = some a ↔ mapRange others fileSize p len = some a := by
    rw [certified_iff ok, certified_iff (layout_ext ok same)]
    simp only [same]
  cases first : mapRange segments fileSize p len with
  | some a => exact ((obs a).mp first).symm
  | none =>
    cases last : mapRange others fileSize p len with
    | none => rfl
    | some b => exact first.symm.trans ((obs b).mpr last)

/-- Moving inside a certified field commutes with address translation.
A zero-length subrange at the exclusive end needs a separate start lookup. -/
theorem mapRange_subrange (ok : layoutOk segments fileSize)
    (h : mapRange segments fileSize p n = some a) (i len : Nat)
    (inside : i < n) (fit : i + len ≤ n) :
    mapRange segments fileSize (p + i) len = some (a + i) := by
  obtain ⟨s, sm, load, lo, _, hi, rfl⟩ := (certified_iff ok).mp h
  apply (certified_iff ok).mpr
  refine ⟨s, sm, load, by omega, by omega, by omega, ?_⟩
  unfold translate; omega

/-- Independent byte-level loader model, before applying relocations. -/
def loadedByte (segments : List Segment) (file : Nat → Nat) (p : Nat) : Option Nat := do
  let s ← segments.find? (resident p)
  return if p < s.vaddr + s.filesz then file (translate s p) else 0

/-- Removing a vacuous header anywhere in the list leaves every
file translation and every loaded byte unchanged, even when other
headers overlap. This requires no validity assumption on the list. -/
theorem empty_load {pre post : List Segment}
    (empty : s.filesz = 0) (absent : s.memsz = 0) (file : Nat → Nat) :
    offsetOf (pre ++ s :: post) p = offsetOf (pre ++ post) p ∧
    mapRange (pre ++ s :: post) fileSize p n = mapRange (pre ++ post) fileSize p n ∧
    loadedByte (pre ++ s :: post) file p = loadedByte (pre ++ post) file p := by
  have miss : hit p s = false := by simp [hit,empty]; omega
  have outside : resident p s = false := by simp [resident,absent]
  simp [offsetOf,mapRange,loadedByte,List.find?_append,miss,outside]

theorem loaded_range (ok : layoutOk segments fileSize) (h : mapRange segments fileSize p n = some a)
    (file : Nat → Nat) (i : Nat) (inside : i < n) :
    offsetOf segments (p + i) = some (a + i) ∧
      loadedByte segments file (p + i) = some (file (a + i)) := by
  have sub := mapRange_subrange ok h i 1 inside (by omega)
  refine ⟨(mapRange_sound sub).1, ?_⟩
  obtain ⟨s, sel, _, _, tr⟩ := mapRange_spec.mp sub
  have sm := List.mem_of_find?_eq_some sel
  have hs := List.find?_some sel
  have chosen := select_unique ok (p := p + i) (test := resident (p + i))
    (fun _ _ e => e) sm (hit_resident ok sm hs)
  simp only [hit, Nat.lt_min, decide_eq_true_eq] at hs
  simp [loadedByte, chosen, hs.2.2.1, tr]

/-- A BSS address has a defined initial memory value but no file byte. -/
theorem bss (ok : layoutOk segments fileSize) (sm : s ∈ segments)
    (load : s.kind = 1) (lo : s.vaddr + s.filesz ≤ p) (hi : p < s.vaddr + s.memsz)
    (file : Nat → Nat) : offsetOf segments p = none ∧ loadedByte segments file p = some 0 := by
  have res : resident p s := by simp only [resident, decide_eq_true_eq]; omega
  constructor
  · apply offsetOf_none.mpr
    intro t tm ht
    have eq := unique ok sm tm res (hit_resident ok tm ht)
    subst t
    simp only [hit, Nat.lt_min, decide_eq_true_eq] at ht
    omega
  · have chosen := select_unique ok (p := p) (test := resident p) (fun _ _ e => e) sm res
    simp [loadedByte, chosen, Nat.not_lt_of_ge lo]


theorem mapRange_shrink (h : mapRange segments fileSize p n = some a) (le : m ≤ n) :
    mapRange segments fileSize p m = some a := by
  obtain ⟨s, sel, ok, hi, tr⟩ := mapRange_spec.mp h
  exact mapRange_spec.mpr ⟨s, sel, ok, by omega, tr⟩

theorem byte_iff (ok : layoutOk segments fileSize) :
    mapRange segments fileSize p 1 = some a ↔ offsetOf segments p = some a := by
  refine ⟨fun h => (mapRange_sound h).1, ?_⟩
  unfold offsetOf
  cases sel : segments.find? (hit p) with
  | none => simp
  | some s =>
    have hs := List.find?_some sel
    simp only [hit, Nat.lt_min, decide_eq_true_eq] at hs
    have w := well_of_layout ok (List.mem_of_find?_eq_some sel) hs.1
    have cert : mapRange segments fileSize p 1 = some (translate s p) :=
      mapRange_spec.mpr ⟨s, sel, w, by omega, rfl⟩
    have orig := (mapRange_sound cert).1
    simp only [offsetOf, sel] at orig
    intro e
    exact cert.trans (orig.symm.trans e)

theorem offsetOf_injective (ok : layoutOk segments fileSize)
    (hp : offsetOf segments p = some a) (hq : offsetOf segments q = some a) : p = q := by
  by_cases eq : p = q
  · exact eq
  have sep := mapRange_disjoint ok ((byte_iff ok).mpr hp) ((byte_iff ok).mpr hq) (by omega)
  omega

/-- A file-backed address reads precisely the selected file byte.
With no file byte, defaulting an unmapped address to zero agrees with
the initial value of any resident BSS byte. -/
theorem loaded_default (ok : layoutOk segments fileSize) (file : Nat → Nat) (p : Nat) :
    (loadedByte segments file p).getD 0 = ((offsetOf segments p).map file).getD 0 := by
  cases h : offsetOf segments p with
  | some a =>
    have loaded := (loaded_range ok ((byte_iff ok).mpr h) file 0 (by decide)).2
    simpa using congrArg (fun x : Option Nat => x.getD 0) loaded
  | none =>
    unfold loadedByte
    cases sel : segments.find? (resident p) with
    | none => rfl
    | some s =>
      have sm := List.mem_of_find?_eq_some sel
      have hs := List.find?_some sel
      simp only [resident, decide_eq_true_eq] at hs
      have w := well_of_layout ok sm hs.1
      have miss := offsetOf_none.mp h s sm
      simp only [well, hit, Nat.lt_min, decide_eq_true_eq] at w miss
      simp [show ¬ p < s.vaddr + s.filesz by omega]


/-! Added areas. The fallback in bald-elf-replace-relr::offset tries
code, rodata and data only after every existing segment misses. This
models any number of fallback areas in encounter order. -/

structure Area where
  vaddr : Nat
  offset : Nat
  used : Nat
  capacity : Nat
  deriving Repr, DecidableEq

def Area.valid (x : Area) : Prop :=
  x.used ≤ x.capacity ∧ x.vaddr + x.capacity ≤ limit ∧ x.offset + x.capacity ≤ limit

def Area.load (x : Area) : Segment := ⟨1, x.offset, x.vaddr, x.capacity, x.capacity⟩

def added (p : Nat) (x : Area) : Bool :=
  if x.vaddr ≤ p then decide (p - x.vaddr < x.capacity) else false

def patchOffset (segments : List Segment) (areas : List Area) (p : Nat) : Option Nat :=
  match offsetOf segments p with
  | some atFile => some atFile
  | none => (areas.find? (added p)).map (fun x => x.offset + (p - x.vaddr))

private theorem added_hit {x : Area} (ok : x.valid) (p : Nat) :
    added p x = hit p x.load := by
  simp only [Area.valid, hit, Area.load, Nat.lt_min, added] at ok ⊢
  split <;> apply Bool.eq_iff_iff.mpr <;> simp <;> omega

private theorem area_offset (areas : List Area) (p : Nat)
    (valid : ∀ x ∈ areas, Area.valid x) :
    (areas.find? (added p)).map (fun x => x.offset + (p - x.vaddr)) =
      offsetOf (areas.map Area.load) p := by
  induction areas with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forall_mem_cons] at valid
    simp only [offsetOf, List.map_cons, List.find?_cons, ← added_hit valid.1]
    cases e : added p x with
    | false => exact ih valid.2
    | true =>
      have bound : x.offset + (p - x.vaddr) < limit + 1 := by
        have cap := valid.1.2.2
        simp only [added] at e
        split at e
        · simp only [decide_eq_true_eq] at e
          omega
        · contradiction
      simp [Area.load, translate, Nat.mod_eq_of_lt bound]

/-- View the ordered fallback as a suffix of capacity-sized synthetic
segments. The equality does not need disjointness or an address in the
used prefix. Existing segments can shadow any number of added areas. -/
theorem patchOffset_eq (segments : List Segment) (areas : List Area)
    (valid : ∀ x ∈ areas, Area.valid x) (p : Nat) :
    patchOffset segments areas p = offsetOf (segments ++ areas.map Area.load) p := by
  rw [patchOffset, offsetOf_append]
  cases offsetOf segments p with
  | none => exact area_offset areas p valid
  | some => rfl

theorem patchOffset_first (hitOld : offsetOf segments p = some a) (areas : List Area) :
    patchOffset segments areas p = some a := by simp [patchOffset, hitOld]

theorem patchOffset_disjoint {areas : List Area} (valid : ∀ x ∈ areas, Area.valid x)
    (ok : layoutOk (segments ++ areas.map Area.load) fileSize)
    (hp : mapRange (segments ++ areas.map Area.load) fileSize p n = some a)
    (hq : mapRange (segments ++ areas.map Area.load) fileSize q m = some b)
    (sep : p + n ≤ q ∨ q + m ≤ p) :
    patchOffset segments areas p = some a ∧ patchOffset segments areas q = some b ∧
    a + n ≤ fileSize ∧ b + m ≤ fileSize ∧ (a + n ≤ b ∨ b + m ≤ a) := by
  rw [patchOffset_eq segments areas valid, patchOffset_eq segments areas valid]
  exact ⟨(mapRange_sound hp).1, (mapRange_sound hq).1, (mapRange_sound hp).2,
    (mapRange_sound hq).2, mapRange_disjoint ok hp hq sep⟩

end Relr.Mapping
