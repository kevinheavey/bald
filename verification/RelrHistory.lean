import RelrCodec

namespace Relr
namespace History

/-!
RELR history at word granularity. Addresses name independent word slots.
The caller supplies the outcome of space, mapping, cursor and other checks.
An accepted edit carries addends as bit patterns. A refused edit publishes
nothing. This model covers the packed stream, before processing residual RELA.
-/

private def insertSite (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x < y then x :: y :: ys
              else if x = y then y :: ys else y :: insertSite x ys

private theorem mem_insertSite (p x : Nat) (xs : List Nat) :
    p ∈ insertSite x xs ↔ p = x ∨ p ∈ xs := by
  induction xs with
  | nil => simp [insertSite]
  | cons y ys ih =>
    by_cases h : x < y
    · simp [insertSite, h]
    by_cases e : x = y
    · simp [insertSite, e]
    simp [insertSite, h, e, ih, or_left_comm]

private theorem sorted_insertSite (x : Nat) {xs : List Nat} (hs : xs.Pairwise (· < ·)) :
    (insertSite x xs).Pairwise (· < ·) := by
  induction xs with
  | nil => simp [insertSite]
  | cons y ys ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp hs
    by_cases h : x < y
    · rw [insertSite, ite_eq_left h]
      refine List.pairwise_cons.mpr ⟨?_, hs⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact h
      · exact Nat.lt_trans h (head z hz)
    by_cases e : x = y
    · rw [insertSite, ite_eq_right h, ite_eq_left e]
      exact hs
    rw [insertSite, ite_eq_right h, ite_eq_right e]
    refine List.pairwise_cons.mpr ⟨?_, ih tail⟩
    intro z hz
    rcases (mem_insertSite z x ys).mp hz with rfl | hz
    · omega
    · exact head z hz

/-- A concrete sort and deduplication of the retained and newly packed sites. -/
def canonical (xs : List Nat) : List Nat := xs.foldr insertSite []

theorem canonical_mem (p : Nat) (xs : List Nat) : p ∈ canonical xs ↔ p ∈ xs := by
  unfold canonical
  induction xs with
  | nil => simp
  | cons x xs ih => simp [mem_insertSite, ih]

theorem canonical_sorted (xs : List Nat) : (canonical xs).Pairwise (· < ·) := by
  unfold canonical
  induction xs with
  | nil => simp
  | cons x xs ih => exact sorted_insertSite x ih

abbrev Memory := Nat → Nat

def modulus (w : Nat) : Nat := 256 ^ w

structure Record where
  site : Nat
  addend : Nat
  relative : Bool
  symbol : Nat

def packed (r : Record) : Bool := r.relative && r.symbol == 0 && r.site % 2 == 0

def targets (rs : List Record) : List Nat := (rs.filter packed).map Record.site

theorem targets_even {p : Nat} {rs : List Record} (h : p ∈ targets rs) : p % 2 = 0 := by
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
  have hp := (List.mem_filter.mp hr).2
  simp [packed] at hp
  exact hp.2

/-- The actual addend writes run in input order. -/
def write (w : Nat) (m : Memory) (r : Record) : Memory :=
  if packed r then fun p => if p = r.site then r.addend % modulus w else m p else m

/-- The independent pointwise specification gives the last matching record priority. -/
def latest (w p : Nat) : List Record → Option Nat
  | [] => none
  | r :: rs =>
    match latest w p rs with
    | some value => some value
    | none => if r.site = p ∧ r.relative ∧ r.symbol = 0 ∧ p % 2 = 0
              then some (r.addend % modulus w) else none

theorem target_iff (w p : Nat) (rs : List Record) :
    p ∈ targets rs ↔ (latest w p rs).isSome = true := by
  induction rs with
  | nil => simp [targets, latest]
  | cons r rs ih =>
    change p ∈ ((r :: rs).filter packed).map Record.site ↔ _
    rw [List.filter_cons, latest]
    by_cases hp : packed r = true
    · rw [ite_eq_left hp, List.map_cons, List.mem_cons]
      rw [show (rs.filter packed).map Record.site = targets rs from rfl, ih]
      by_cases e : r.site = p
      · subst p
        simp [packed] at hp
        cases latest w r.site rs <;> simp [hp.1.1, hp.1.2, hp.2]
      · cases latest w p rs <;> simp [e, Ne.symm e]
    rw [ite_eq_right hp, show (rs.filter packed).map Record.site = targets rs from rfl, ih]
    have hn : ¬ (r.site = p ∧ r.relative ∧ r.symbol = 0 ∧ p % 2 = 0) := by
      rintro ⟨rfl, a, b, c⟩
      exact hp (by simp [packed, a, b, c])
    cases latest w p rs <;> simp [hn]

theorem writes_latest (w p : Nat) (rs : List Record) (m : Memory) :
    rs.foldl (write w) m p = (latest w p rs).getD (m p) := by
  induction rs generalizing m with
  | nil => simp [latest]
  | cons r rs ih =>
    rw [List.foldl_cons, ih, latest]
    cases latest w p rs with
    | some v => rfl
    | none =>
      by_cases e : r.site = p
      · subst p
        cases hr : r.relative <;> by_cases hs : r.symbol = 0 <;>
          by_cases ha : r.site % 2 = 0 <;> simp [write, packed, hr, hs, ha]
      · by_cases hp : packed r = true <;> simp [write, hp, e, Ne.symm e]

structure Image where
  table : List Nat
  words : Memory

/-- No codec, sorting, or table extent participates in the reference state. -/
structure Fresh where
  live : Nat → Bool
  words : Memory

structure Edit where
  gone : Nat → Bool
  records : List Record
  padding : Nat
  accepted : Bool

/-- The state stores the actual encoded stream. Both the word codec and the
wire codec below have this interface. Only the wire codec needs a site bound. -/
structure Codec where
  emit : List Nat → Nat → List Nat
  read : List Nat → List Nat
  fits : Nat → Prop

def Correct (c : Codec) : Prop :=
  ∀ xs : List Nat, xs.Pairwise (· < ·) → (∀ p ∈ xs, p % 2 = 0) →
    (∀ p ∈ xs, c.fits p) → ∀ n : Nat, c.read (c.emit xs n) = xs

def wordCodec (w : Nat) : Codec :=
  ⟨fun xs n => encode w xs ++ List.replicate n 1, decode w, fun _ => True⟩

theorem word_correct (w : Nat) (hw : w = 4 ∨ w = 8) : Correct (wordCodec w) :=
  fun xs hs he _ n => roundTrip w hw xs hs he n

/-- Only newly packed records from accepted edits require representable
addresses. Refused attempts and records returned to RELA need no bounds. -/
def Fits (c : Codec) (e : Edit) : Prop :=
  e.accepted = true → ∀ p ∈ targets e.records, c.fits p

/-- The empty stream must not start with a padding bitmap. -/
def publish (c : Codec) (sites : List Nat) (padding : Nat) : List Nat :=
  let xs := canonical sites
  c.emit xs (if xs.isEmpty then 0 else padding)

private theorem published (c : Codec) (hc : Correct c) (xs : List Nat)
    (he : ∀ p ∈ xs, p % 2 = 0) (hf : ∀ p ∈ xs, c.fits p) (n : Nat) :
    c.read (publish c xs n) = canonical xs :=
  hc _ (canonical_sorted xs)
    (fun p hp => he p ((canonical_mem p xs).mp hp))
    (fun p hp => hf p ((canonical_mem p xs).mp hp)) _

/-- Read the previous image's physical table on every successful edit. -/
def step (w : Nat) (c : Codec) (i : Image) (e : Edit) : Image :=
  if e.accepted then
    let retained := (c.read i.table).filter (fun p => !e.gone p)
    ⟨publish c (retained ++ targets e.records) e.padding, e.records.foldl (write w) i.words⟩
  else i

def freshStep (w : Nat) (s : Fresh) (e : Edit) : Fresh :=
  if e.accepted then
    ⟨fun p => (s.live p && !e.gone p) || (latest w p e.records).isSome,
     fun p => (latest w p e.records).getD (s.words p)⟩
  else s

/-- A refused attempt can be removed even when further rewrites follow it. -/
theorem retry (w : Nat) (c : Codec) (i : Image) (e : Edit) (h : e.accepted = false) (rest : List Edit) :
    (e :: rest).foldl (step w c) i = rest.foldl (step w c) i := by
  simp [step, h]

structure Agrees (c : Codec) (i : Image) (s : Fresh) : Prop where
  sorted : (c.read i.table).Pairwise (· < ·)
  even : ∀ p ∈ c.read i.table, p % 2 = 0
  fits : ∀ p ∈ c.read i.table, c.fits p
  exactSites : ∀ p, p ∈ c.read i.table ↔ s.live p = true
  exactWords : ∀ p, i.words p = s.words p

private theorem agrees_publish (c : Codec) (hc : Correct c)
    (xs : List Nat) (he : ∀ p ∈ xs, p % 2 = 0) (hf : ∀ p ∈ xs, c.fits p)
    (padding : Nat) (m : Memory) (s : Fresh)
    (hm : ∀ p, p ∈ xs ↔ s.live p = true) (hv : ∀ p, m p = s.words p) :
    Agrees c ⟨publish c xs padding, m⟩ s := by
  have hd := published c hc xs he hf padding
  constructor
  · simpa only [hd] using canonical_sorted xs
  · intro p hp
    apply he
    simpa only [hd, canonical_mem] using hp
  · intro p hp
    apply hf
    simpa only [hd, canonical_mem] using hp
  · intro p
    simp only [hd, canonical_mem, hm]
  · exact hv

/-- The induction step includes reusing a removed address with a new addend,
and adding a site already present among the survivors. -/
theorem agrees_step (w : Nat) (c : Codec) (hc : Correct c) {i : Image} {s : Fresh}
    (h : Agrees c i s) (e : Edit) (hf : Fits c e) :
    Agrees c (step w c i e) (freshStep w s e) := by
  unfold step freshStep
  split
  · rename_i ok
    refine agrees_publish c hc _ ?_ ?_ _ _ _ ?_ ?_
    · intro p hp
      rcases List.mem_append.mp hp with hi | hr
      · exact h.even p (List.mem_filter.mp hi).1
      · exact targets_even hr
    · intro p hp
      rcases List.mem_append.mp hp with hi | hr
      · exact h.fits p (List.mem_filter.mp hi).1
      · exact hf ok p hr
    · intro p
      simp only [List.mem_append, List.mem_filter, h.exactSites, target_iff w,
                 Bool.or_eq_true, Bool.and_eq_true]
    · intro p
      simp only [writes_latest, h.exactWords]
  · exact h

theorem agrees_history (w : Nat) (c : Codec) (hc : Correct c) (es : List Edit)
    (hf : ∀ e ∈ es, Fits c e)
    {i : Image} {s : Fresh} (h : Agrees c i s) :
    Agrees c (es.foldl (step w c) i) (es.foldl (freshStep w) s) := by
  induction es generalizing i s with
  | nil => exact h
  | cons e es ih =>
    exact ih (fun a ha => hf a (List.mem_cons_of_mem e ha))
      (agrees_step w c hc h e (hf e (by simp)))

/-- The loader updates memory on every visit, so a duplicate site really
would add the bias twice. The count also distinguishes visits at zero bias. -/
def relocate (w bias : Nat) (m : Memory) (site : Nat) : Memory :=
  fun p => if p = site then (m p + bias) % modulus w else m p

def loader (w bias : Nat) (c : Codec) (i : Image) : Memory :=
  (c.read i.table).foldl (relocate w bias) i.words

def freshLoader (w bias : Nat) (s : Fresh) : Memory :=
  fun p => if s.live p then (s.words p + bias) % modulus w else s.words p

theorem ordered_load (w bias p : Nat) (xs : List Nat)
    (hs : xs.Pairwise (· < ·)) (m : Memory) :
    xs.count p = (if p ∈ xs then 1 else 0) ∧
    xs.foldl (relocate w bias) m p =
      (if p ∈ xs then (m p + bias) % modulus w else m p) := by
  induction xs generalizing m with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp hs
    obtain ⟨hc, hl⟩ := ih tail (relocate w bias m x)
    rw [List.foldl_cons, hl, List.count_cons, hc]
    by_cases h : p = x
    · subst p
      have missed : x ∉ xs := fun hx => Nat.lt_irrefl x (head x hx)
      simp [missed, relocate]
    · simp [h, Ne.symm h, relocate]

theorem agrees_load (w bias : Nat) {c : Codec} {i : Image} {s : Fresh} (h : Agrees c i s) :
    loader w bias c i = freshLoader w bias s ∧
    ∀ p, (c.read i.table).count p = if s.live p then 1 else 0 := by
  have observed := fun p => ordered_load w bias p _ h.sorted i.words
  constructor
  · funext p
    simpa only [loader, freshLoader, h.exactSites, h.exactWords] using (observed p).2
  · intro p
    simpa only [h.exactSites] using (observed p).1

def initial (c : Codec) (sites : List Nat) (padding : Nat) (m : Memory) : Image :=
  ⟨publish c sites padding, m⟩

def freshInitial (sites : List Nat) (m : Memory) : Fresh :=
  ⟨fun p => decide (p ∈ sites), m⟩

/-- General composition rule. The same codec reads the previous publication
on the next edit and supplies the final stream to the loader. -/
theorem history_loader_of_codec (w : Nat) (c : Codec) (hc : Correct c)
    (sites : List Nat) (he : ∀ p ∈ sites, p % 2 = 0) (hf : ∀ p ∈ sites, c.fits p)
    (padding : Nat) (m : Memory) (es : List Edit) (hedits : ∀ e ∈ es, Fits c e) (bias : Nat) :
    let i := es.foldl (step w c) (initial c sites padding m)
    let s := es.foldl (freshStep w) (freshInitial sites m)
    loader w bias c i = freshLoader w bias s ∧
      ∀ p, (c.read i.table).count p = if s.live p then 1 else 0 := by
  apply agrees_load
  apply agrees_history w c hc es hedits
  exact agrees_publish c hc sites he hf padding m (freshInitial sites m)
    (by intro p; simp [freshInitial]) (fun _ => rfl)

/-- For either ELF word size, arbitrary even input sites (duplicates allowed),
arbitrary initial memory, and any finite sequence of edits and refusals,
the last published table applies the load bias exactly once per live site.
All words, including those outside the live set, match the pointwise model. -/
theorem history_loader (w : Nat) (hw : w = 4 ∨ w = 8) (sites : List Nat)
    (he : ∀ p ∈ sites, p % 2 = 0) (padding : Nat) (m : Memory) (es : List Edit) (bias : Nat) :
    let c := wordCodec w
    let i := es.foldl (step w c) (initial c sites padding m)
    let s := es.foldl (freshStep w) (freshInitial sites m)
    loader w bias c i = freshLoader w bias s ∧
      ∀ p, (decode w i.table).count p = if s.live p then 1 else 0 :=
  history_loader_of_codec w (wordCodec w) (word_correct w hw) sites he (fun _ _ => trivial)
    padding m es (fun _ _ _ _ _ => trivial) bias

def wireCodec (w : Nat) (be : Bool) : Codec :=
  ⟨emit w be, readWire w be, fun p => p < 256 ^ w⟩

theorem wire_correct (w : Nat) (hw : w = 4 ∨ w = 8) (be : Bool) :
    Correct (wireCodec w be) :=
  fun xs hs he hf n => wireRoundTrip w hw be xs hs he hf n

/-- Each publication stores bytes in the selected endianness. The only new
hypotheses bound the seed addresses and newly packed sites of accepted edits.
The proof carries those bounds across removals, repeated writes and retries. -/
theorem wire_history_loader (w : Nat) (hw : w = 4 ∨ w = 8) (be : Bool)
    (sites : List Nat) (he : ∀ p ∈ sites, p % 2 = 0) (hf : ∀ p ∈ sites, p < 256 ^ w)
    (padding : Nat) (m : Memory) (es : List Edit)
    (hedits : ∀ e ∈ es, e.accepted = true → ∀ p ∈ targets e.records, p < 256 ^ w) (bias : Nat) :
    let c := wireCodec w be
    let i := es.foldl (step w c) (initial c sites padding m)
    let s := es.foldl (freshStep w) (freshInitial sites m)
    loader w bias c i = freshLoader w bias s ∧
      ∀ p, (readWire w be i.table).count p = if s.live p then 1 else 0 :=
  history_loader_of_codec w (wireCodec w be) (wire_correct w hw be) sites he hf
    padding m es hedits bias


/-- The ELF64 little-endian incremental path. Log only edits that actually
commit. A rejected edit or an unreadable source table leaves the previous
publication intact. This models the incremental attempt up to fallback. -/
def replay : Image → List Edit → Image × List Edit
  | i, [] => (i, [])
  | i, e :: es =>
    if e.accepted then
      match readIncremental i.table with
      | none => replay i es
      | some old =>
        let sites := old.filter (fun p => !e.gone p) ++ targets e.records
        let next : Image := ⟨publish (wireCodec 8 false) sites e.padding,
          e.records.foldl (write 8) i.words⟩
        let later := replay next es
        (later.1, e :: later.2)
    else replay i es

private theorem replay_spec (i : Image) (es : List Edit) :
    (replay i es).1 = (replay i es).2.foldl (step 8 (wireCodec 8 false)) i ∧
    ∀ e ∈ (replay i es).2, e ∈ es := by
  induction es generalizing i with
  | nil => simp [replay]
  | cons e es ih =>
    have skip : (replay i es).1 = (replay i es).2.foldl (step 8 (wireCodec 8 false)) i ∧
        ∀ a ∈ (replay i es).2, a ∈ e :: es :=
      ⟨(ih i).1, fun a h => List.mem_cons_of_mem e ((ih i).2 a h)⟩
    by_cases accepted : e.accepted = true
    · rw [replay, ite_eq_left accepted, incrementalSpec]
      by_cases ok : i.table.length % 8 = 0 ∧ readable none (readWords 8 false (i.table.length / 8) i.table)
      · rw [ite_eq_left ok]
        let next := step 8 (wireCodec 8 false) i e
        have h := ih next
        simp only [next, step, ite_eq_left accepted, wireCodec] at h
        simp only [List.foldl_cons, step, ite_eq_left accepted, wireCodec]
        refine ⟨h.1, ?_⟩
        intro a ha
        exact List.mem_cons.mpr ((List.mem_cons.mp ha).imp_right (h.2 a))
      · rw [ite_eq_right ok]
        exact skip
    · rw [replay, ite_eq_right accepted]
      exact skip

/-- Compare the result of checked incremental reads with a reference that
knows only the committed edits, never the packed table or its cursor. -/
theorem checked_history_loader (sites : List Nat) (he : ∀ p ∈ sites, p % 2 = 0)
    (hf : ∀ p ∈ sites, p < 256 ^ 8) (padding : Nat) (m : Memory) (es : List Edit)
    (hedits : ∀ e ∈ es, e.accepted = true → ∀ p ∈ targets e.records, p < 256 ^ 8) (bias : Nat) :
    let c := wireCodec 8 false
    let result := replay (initial c sites padding m) es
    let s := result.2.foldl (freshStep 8) (freshInitial sites m)
    loader 8 bias c result.1 = freshLoader 8 bias s ∧
      ∀ p, (readWire 8 false result.1.table).count p = if s.live p then 1 else 0 := by
  obtain ⟨eq, sub⟩ := replay_spec (initial (wireCodec 8 false) sites padding m) es
  dsimp only
  rw [eq]
  exact wire_history_loader 8 (Or.inr rfl) false sites he hf padding m _
    (fun e h => hedits e (sub e h)) bias

end History
end Relr
