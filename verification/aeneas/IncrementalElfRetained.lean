import ChangedNames
import Straight

/-! Section accounting for ordinary objects without collection, groups, folding
or special sections. The full input lists eligible section indices, independently
of the patch. Old image indices, current file order and the work list of
objects being laid out are three different index spaces. -/
open Aeneas ChangedNames
namespace IncrementalElfRetained

abbrev File := Std.U32
abbrev Spelling := List Std.U8
abbrev Section := ChangedNames.Part File

structure Object where
  file : File
  eligible : List Nat

inductive Source where
  | prior (oldSlot : Nat)
  | work (batchSlot : Nat)

structure Row extends Object where
  source : Source

structure Tables where
  old : List Object
  current : List Row
  batch : List Object

def Object.contains (o : Object) (s : Section) : Prop := s.1 = o.file ∧ s.2 ∈ o.eligible

def Active (t : Tables) (s : Section) : Prop :=
  ∃ r ∈ t.current, r.toObject.contains s

/-- Resolve a current row through its origin. A new object needs no old
index. A deleted old row contributes nothing, even if its slot is reused. -/
def Present (t : Tables) (live : Nat → Nat → Prop) (r : Row) (i : Nat) : Prop :=
  match r.source with
  | .prior j => ∃ o, t.old[j]? = some o ∧ o.file = r.file ∧ i ∈ o.eligible
  | .work k => ∃ o, t.batch[k]? = some o ∧ o.file = r.file ∧ live k i

def Retained (t : Tables) (live : Nat → Nat → Prop) (s : Section) : Prop :=
  ∃ r ∈ t.current, s.1 = r.file ∧ Present t live r s.2

/-- Unchanged input rows retain their original section numbering. Check
the file and input inventory at the indicated slot, not just its bounds. -/
def Indexed (t : Tables) : Prop := ∀ r ∈ t.current,
  match r.source with
  | .prior j => t.old[j]? = some r.toObject
  | .work k => t.batch[k]? = some r.toObject

def Exact (t : Tables) (live : Nat → Nat → Prop) : Prop :=
  ∀ k o, t.batch[k]? = some o → ∀ i, live k i ↔ i ∈ o.eligible

variable {t : Tables} {live : Nat → Nat → Prop}

theorem inventory (idx : Indexed t) (bits : Exact t live) (s : Section) :
    Retained t live s ↔ Active t s := by
  have row (r : Row) (mem : r ∈ t.current) : Present t live r s.2 ↔ s.2 ∈ r.eligible := by
    have atSlot := idx r mem
    cases h : r.source with
    | prior j =>
      rw [h] at atSlot
      simp [Present,h,atSlot]
    | work k =>
      rw [h] at atSlot
      simp [Present,h,atSlot,bits k r.toObject atSlot]
  unfold Retained Active Object.contains
  exact exists_congr fun r => and_congr_right fun mem => and_congr_right fun _ => row r mem

theorem gone {f : File} (absent : ∀ r ∈ t.current, r.file ≠ f) (i : Nat) :
    ¬Retained t live (f,i) := by
  rintro ⟨r,h,e,_⟩
  exact absent r h e.symm

variable {Say : Type} {c : Command File Spelling Say} {new : Link File Spelling Say}
  {before p : Patched File Spelling}

/-- The projection of the saved image, the current work list and the
no-GC command. No hypothesis relates patch membership to reachability. -/
structure View (t : Tables) (live : Nat → Nat → Prop) (c : Command File Spelling Say)
    (new : Link File Spelling Say) (before p : Patched File Spelling) : Prop where
  order : Indexed t
  old : ∀ s, before.has s ↔ ∃ o ∈ t.old, o.contains s
  work : ∀ o ∈ t.batch, p.repaired o.file
  image : ∀ s, p.has s ↔ Retained t live s
  noGC : ∀ s, c.root new.means new.said s ↔ Active t s

theorem there (v : View t live c new before p) (s : Section) (has : p.has s)
    (same : ¬p.repaired s.1) : before.has s := by
  obtain ⟨r,_,file,h⟩ := (v.image s).mp has
  unfold Present at h
  split at h
  · obtain ⟨o,get,eq,mem⟩ := h
    exact (v.old s).mpr ⟨o,List.mem_of_getElem? get,file.trans eq.symm,mem⟩
  · obtain ⟨o,get,eq,_⟩ := h
    exact (same (by rw [file,← eq]; exact v.work o (List.mem_of_getElem? get))).elim

theorem roots (v : View t live c new before p) (bits : Exact t live) (s : Section)
    (root : c.root new.means new.said s) : p.has s :=
  (v.image s).mpr ((inventory v.order bits s).mpr ((v.noGC s).mp root))

theorem reached (v : View t live c new before p) (bits : Exact t live) (s : Section)
    (has : p.has s) : Reached c new s :=
  .root ((v.noGC s).mpr ((inventory v.order bits s).mp ((v.image s).mp has)))

#print axioms inventory
#print axioms gone
#print axioms there
#print axioms roots
#print axioms reached
end IncrementalElfRetained
