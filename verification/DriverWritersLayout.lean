import ImagePlacesProofs

/-! Only the file half of the layout check is needed for concurrent writes.
In particular this does not use LayoutImage.separate. -/
namespace DriverWriters
open SystemLink.Stages

inductive Group where
  | inputs | dynamic | frames | notes | tables | headers
  deriving DecidableEq

structure Plan where
  rooms : Array LayoutRoom
  image : LayoutImage
  writer : LayoutRoom → Place → Group
  /-- Offset of the symbol tables, where the driver splits off the tail. -/
  base : Nat
  size : Nat

namespace Plan
variable (p : Plan)

def front := 64 + p.image.table.2

def Room (g : Group) (i : Nat) : Prop :=
  ∃ r q, (r,q) ∈ p.image.solid p.rooms ∧ r.zero = false ∧ p.writer r q = g ∧ q.offset ≤ i ∧ i < q.offset + q.size

structure Checked : Prop where
  files : p.image.files p.rooms = true
  fits : ∀ r q, (r,q) ∈ p.image.solid p.rooms → r.zero = false → q.offset + q.size ≤ p.image.finish
  sorted : p.front ≤ p.image.finish ∧ p.image.finish ≤ p.base ∧ p.base ≤ p.size

variable {p} {i : Nat} {a b : Group}

theorem bounds (ok : p.Checked) (h : p.Room a i) : p.front ≤ i ∧ i < p.image.finish := by
  obtain ⟨r,q,mem,z,_,lo,hi⟩ := h
  have end_ := ok.fits r q mem z
  have ranges := LayoutImage.apart_pairs (Bool.and_eq_true_iff.mp ok.files).2
  obtain ⟨head,rest⟩ := List.pairwise_cons.mp ranges
  have m : (q.offset,q.size) ∈ (p.image.solid p.rooms).filterMap (fun (r,q) => p.image.filed r q) :=
    List.mem_filterMap.mpr ⟨(r,q),mem,by simp [LayoutImage.filed,z]⟩
  have first := head _ (List.mem_cons_of_mem _ m)
  have second := (List.pairwise_cons.mp rest).1 _ m
  simp only [LayoutImage.table] at first second
  unfold front LayoutImage.table
  omega

theorem unique (ok : p.Checked) (x : p.Room a i) (y : p.Room b i) : a = b := by
  obtain ⟨r,q,m,z,rfl,lo,hi⟩ := x
  obtain ⟨s,t,n,u,rfl,lo',hi'⟩ := y
  have ranges := LayoutImage.apart_pairs (Bool.and_eq_true_iff.mp ok.files).2
  have pairs := List.pairwise_filterMap.mp (List.pairwise_cons.mp (List.pairwise_cons.mp ranges).2).2
  let atByte := fun v : LayoutRoom × Place => v.1.zero = false ∧ v.2.offset ≤ i ∧ i < v.2.offset + v.2.size
  let same := fun v w : LayoutRoom × Place => atByte v → atByte w → p.writer v.1 v.2 = p.writer w.1 w.2
  have rel : (p.image.solid p.rooms).Pairwise same := by
    apply pairs.imp
    rintro ⟨r₁,q₁⟩ ⟨r₂,q₂⟩ sep ⟨z₁,l₁,h₁⟩ ⟨z₂,l₂,h₂⟩
    simp only at z₁ z₂ l₁ h₁ l₂ h₂
    have := sep (q₁.offset,q₁.size) (by simp [LayoutImage.filed,z₁]) (q₂.offset,q₂.size) (by simp [LayoutImage.filed,z₂])
    simp only at this
    omega
  exact rel.forall_of_forall_of_flip (fun _ _ _ _ => rfl) (rel.imp fun h x y => (h y x).symm)
    m n ⟨z,lo,hi⟩ ⟨u,lo',hi'⟩

#print axioms bounds
#print axioms unique
end Plan
end DriverWriters
