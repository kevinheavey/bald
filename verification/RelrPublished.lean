import RelrHistory

/-! X78 and X79. One arbitrary application word is enough to compare
loader results. Only the physical side decodes the table. The independent
reference checks input membership and takes the last eligible addend. -/
namespace Relr.Published
open History

structure Physical where
  table : List Nat
  value : Nat

structure Reference where
  live : Bool
  value : Nat

def full (q : Nat) (sites : List Nat) (value : Nat) : Reference :=
  ⟨decide (q ∈ sites), value⟩

def patch (q : Nat) (gone : Nat → Bool) (rows : List Record) (old : Reference) : Reference :=
  let last := latest 8 q rows
  ⟨old.live && !gone q || last.isSome, last.getD old.value⟩

/-- A refused attempt has no effect on either observation. -/
def select {α : Type} (old : α) (candidate : Option α) := candidate.getD old

def loadWord (w : Nat) (big : Bool) (q bias : Nat) (i : Physical) :=
  ((readWire w big i.table).foldl (relocate w bias) (fun _ => i.value) q) % modulus w

def expected (w bias : Nat) (r : Reference) :=
  (r.value + if r.live then bias else 0) % modulus w

structure Agrees (w : Nat) (big : Bool) (q : Nat) (i : Physical) (r : Reference) : Prop where
  ordered : (readWire w big i.table).Pairwise (· < ·)
  addresses : ∀ x ∈ readWire w big i.table, x % 2 = 0 ∧ x < modulus w
  present : q ∈ readWire w big i.table ↔ r.live
  value : i.value = r.value

theorem empty (w : Nat) (big : Bool) (q value : Nat) :
    Agrees w big q ⟨[], value⟩ ⟨false, value⟩ := by
  have nil : readWire w big [] = [] := by simp [readWire, readWords, decode, Relr.load]
  constructor <;> simp [nil]

theorem observe (w : Nat) (big : Bool) (q bias : Nat) (i : Physical) (r : Reference)
    (h : Agrees w big q i r) :
    (readWire w big i.table).count q = (if r.live then 1 else 0) ∧
    loadWord w big q bias i = expected w bias r := by
  obtain ⟨visits, result⟩ := ordered_load w bias q _ h.ordered (fun _ => i.value)
  simp only [h.present] at visits result
  refine ⟨visits, ?_⟩
  rw [loadWord, result, h.value]
  cases live : r.live <;> simp [expected, live]

theorem placed (w : Nat) (big : Bool) (q value : Nat) (sites table : List Nat)
    (valid : ∀ x ∈ sites, x % 2 = 0 ∧ x < modulus w)
    (read : readWire w big table = canonical sites) :
    Agrees w big q ⟨table, value⟩ (full q sites value) := by
  constructor
  · rw [read]; exact canonical_sorted _
  · simpa only [read, canonical_mem] using valid
  · simp [read, canonical_mem, full]
  · rfl

def retained (gone : Nat → Bool) (xs : List Nat) := xs.filter (fun x => !gone x)

/-- A patch can remove and reinsert the same site. Its new addend is
the last matching input even if the site was retained or repeated. -/
theorem patched (q : Nat) (i : Physical) (r : Reference) (h : Agrees 8 false q i r)
    (gone : Nat → Bool) (rows : List Record)
    (fit : ∀ x ∈ targets rows, x < modulus 8)
    (table : List Nat) (value : Nat)
    (read : readWire 8 false table =
      canonical (retained gone (readWire 8 false i.table) ++ targets rows))
    (writes : value = rows.foldl (write 8) (fun _ => i.value) q) :
    Agrees 8 false q ⟨table, value⟩ (patch q gone rows r) := by
  constructor
  · rw [read]; exact canonical_sorted _
  · intro x hx
    rw [read, canonical_mem, List.mem_append] at hx
    rcases hx with kept | added
    · exact h.addresses x (List.mem_filter.mp kept).1
    · exact ⟨targets_even added, fit _ added⟩
  · simp [read, canonical_mem, retained, h.present, target_iff 8, patch]
  · rw [writes, writes_latest, h.value]; rfl

theorem selected (w : Nat) (big : Bool) (q : Nat) (i : Physical) (r : Reference)
    (h : Agrees w big q i r) (a : Option Physical) (b : Option Reference)
    (decision : a.isSome = b.isSome)
    (commit : ∀ x y, a = some x → b = some y → Agrees w big q x y) :
    Agrees w big q (select i a) (select r b) := by
  cases a <;> cases b <;> simp only [Option.isSome_none, Option.isSome_some] at decision
  · exact h
  · contradiction
  · contradiction
  · exact commit _ _ rfl rfl

end Relr.Published
