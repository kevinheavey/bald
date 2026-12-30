import SlotTables

/-! What the scan of a file notes, in plain types. Bald's scan and its tables are translated apart, so each has types of its own for the same things. Both sides say here what they mean. -/
namespace SystemLink.Stages
open Relr Meaning

/-- A symbol: a global by its number, or a local one by its file and its place there. -/
inductive Name where
  | global (n : Nat)
  | own (file symbol : Nat)
  deriving DecidableEq, Repr

structure SlotNotes where
  /-- Globals that code calls. -/
  calls : List Nat := []
  /-- Globals whose address has to be in this file. -/
  fixed : List Nat := []
  /-- Words of the GOT. The one for the module of the file is for no symbol. -/
  words : List (Slot × Option Name) := []
  /-- IFUNCs of the image, and those whose address something computes. -/
  ifuncs : List Name := []
  stubs : List Name := []
  /-- Fields that may wait for the loader, by section and number of the relocation. -/
  left : List (Nat × Nat) := []

/-- The word is for this key. -/
def keyOf (K : Name → Key) (x : Option Name) : Key := (x.map K).getD 0

/-- **The tables of the link hold these notes.** `K` gives the claim's key of a symbol, `field` the place of a relocation, and `constant` says that a word has its value when linking. -/
structure SlotNotes.Held (s : SlotNotes) (t : SlotTables) (p : Selection) (K : Name → Key) (field : Nat × Nat → Section × Nat) (constant : Nat × Nat → Prop) : Prop where
  calls : ∀ g ∈ s.calls, K (.global g) ∈ t.calls ∨ K (.global g) ∈ t.fixed
  fixed : ∀ g ∈ s.fixed, K (.global g) ∈ t.fixed
  words : ∀ w ∈ s.words, (w.1,keyOf K w.2) ∈ t.words
  ifuncs : ∀ x ∈ s.ifuncs, t.ifuncs.Allocated p.plan.place (K x) (x ∈ s.stubs)
  left : ∀ r ∈ s.left, field r ∈ t.filled ∨ constant r

/-- Fewer notes, or the same ones without repeats, are held too. -/
theorem SlotNotes.Held.less {s u : SlotNotes} {t : SlotTables} {p : Selection} {K : Name → Key} {field : Nat × Nat → Section × Nat} {constant : Nat × Nat → Prop} (h : u.Held t p K field constant)
    (calls : s.calls ⊆ u.calls) (fixed : s.fixed ⊆ u.fixed) (words : s.words ⊆ u.words) (ifuncs : s.ifuncs ⊆ u.ifuncs) (stubs : s.stubs ⊆ u.stubs) (left : s.left ⊆ u.left) :
    s.Held t p K field constant where
  calls g m := h.calls g (calls m)
  fixed g m := h.fixed g (fixed m)
  words w m := h.words w (words m)
  ifuncs x m := (h.ifuncs x (ifuncs m)).imp_right fun ⟨i,e,a,b,c,d⟩ => ⟨i,e,a,b,c,fun q => d (stubs q)⟩
  left r m := h.left r (left m)

/-- A table of words serves all files if it has the words of each. -/
theorem words_of_all {t : SlotTables} {K : Name → Key} {files : List SlotNotes} (all : ∀ s ∈ files, ∀ w ∈ s.words, w ∈ files.flatMap (·.words)) (is : t.words = (files.flatMap (·.words)).map fun w => (w.1,keyOf K w.2)) :
    ∀ s ∈ files, ∀ w ∈ s.words, (w.1,keyOf K w.2) ∈ t.words := fun s m w q => by
  rw [is]; exact List.mem_map.mpr ⟨w,all s m w q,rfl⟩

end SystemLink.Stages
