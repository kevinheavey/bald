import DriverLoadPages
import DriverStaticProtection

/-! Permission consequences of the layout for any view with the same
LOAD rows. No serialization or parsing result is assumed for a specific file. -/
namespace DriverDataPages
open Relr Relr.Dynamic.Place SystemLink SystemLink.Meaning
open DriverStaticProtection
open DriverLoadPages (segment)

/-- Only LOADs affect access. Their alignment is immaterial here. -/
def Access (v : View) (xs : List Load) : Prop :=
  ((v.access.filter (·.1.kind == 1)).map fun h => (h.1,h.2.1)) =
    xs.map fun l => (segment l,l.flags)

theorem access_map (v : View) (xs : List Load) (align : Load → Nat) :
    Access {v with access := xs.map fun l => (segment l,l.flags,align l)} xs := by
  simp [Access,List.filter_map,Function.comp_def,segment]
  rw [List.filter_eq_self.mpr (by intros; rfl)]

variable {v : View} {xs : List Load} {c : Case}

private theorem row_iff (rows : Access v xs) (s : Mapping.Segment) (f : Nat) :
    (∃ k, (s,f,k) ∈ v.access ∧ s.kind = 1) ↔
      ∃ l ∈ xs, segment l = s ∧ l.flags = f := by
  unfold Access at rows
  rw [← show (s,f) ∈ xs.map (fun l => (segment l,l.flags)) ↔
      ∃ l ∈ xs, segment l = s ∧ l.flags = f by simp, ← rows]
  constructor
  · rintro ⟨k,mem,load⟩
    exact List.mem_map.mpr ⟨(s,f,k),List.mem_filter.mpr ⟨mem,beq_iff_eq.mpr load⟩,rfl⟩
  · intro h
    obtain ⟨⟨t,g,k⟩,mem,eq⟩ := List.mem_map.mp h
    change (t,g) = (s,f) at eq
    cases eq
    obtain ⟨access,load⟩ := List.mem_filter.mp mem
    exact ⟨k,access,beq_iff_eq.mp load⟩

theorem allows_iff (rows : Access v xs) (flags a n : Nat) :
    v.allows flags a n = true ↔
      ∃ l ∈ xs, l.flags &&& flags = flags ∧ l.v ≤ a ∧ a+n ≤ l.v+l.mem := by
  rw [View.allows,List.any_eq_true]
  constructor
  · rintro ⟨⟨s,f,k⟩,mem,h⟩
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
    obtain ⟨⟨⟨load,mask⟩,lo⟩,hi⟩ := h
    obtain ⟨l,m,rfl,rfl⟩ := (row_iff rows s f).mp ⟨k,mem,load⟩
    exact ⟨l,m,mask,lo,hi⟩
  · rintro ⟨l,m,mask,lo,hi⟩
    obtain ⟨k,mem,_⟩ := (row_iff rows (segment l) l.flags).mpr ⟨l,m,rfl,rfl⟩
    exact ⟨(segment l,l.flags,k),mem,by simp [segment,mask,lo,hi]⟩

theorem writable_iff (rows : Access c.view xs) (e : Entry) :
    Writable c e ↔
      ∃ l ∈ xs, l.flags &&& 2 = 2 ∧ l.v ≤ e.site ∧ e.site+8 ≤ l.v+l.mem := by
  rw [← allows_iff rows]
  simp [Writable,View.allows,List.any_eq_true,and_assoc]

/-- Startup writes cannot touch any part of this executable load, even
when a word starts before the load and would straddle its boundary. -/
theorem rx_protected {rx : Load} (rows : Access c.view xs) (mem : rx ∈ xs)
    (flags : rx.flags = 5)
    (away : ∀ l ∈ xs, l ≠ rx → l.v+l.mem ≤ rx.v ∨ rx.v+rx.mem ≤ l.v) :
    (∀ a n, rx.v ≤ a → a+n ≤ rx.v+rx.mem → c.view.allows 5 a n = true) ∧
    ∀ e, Writable c e → e.site+8 ≤ rx.v ∨ rx.v+rx.mem ≤ e.site := by
  constructor
  · intro a n lo hi
    exact (allows_iff rows 5 a n).mpr ⟨rx,mem,by rw [flags]; rfl,lo,hi⟩
  · intro e write
    obtain ⟨l,m,mask,lo,hi⟩ := (writable_iff rows e).mp write
    have ne : l ≠ rx := by
      rintro rfl
      rw [flags] at mask
      contradiction
    have := away l m ne
    omega

#print axioms rx_protected
end DriverDataPages
