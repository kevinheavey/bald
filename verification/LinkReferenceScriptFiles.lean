import LinkReferenceRegions

/-! Declared LOADs advertise the greatest alignment of their members.
Keep the full residue, including when a later output in the same LOAD
requires a larger alignment than the first. -/
namespace LinkReference.ScriptPhdr
open Packing

private def largest (gs : List Group) := gs.foldr (fun g n => max g.align n) 0

def width (a : Run) := up (max page (largest a.groups))

theorem member_alignment {a : Run} {g : Group} (mem : g ∈ a.groups) :
    g.align ≤ width a := by
  suffices g.align ≤ largest a.groups from
    Nat.le_trans this (Nat.le_trans (Nat.le_max_right ..) (up_spec _).1)
  unfold largest
  generalize a.groups = gs at mem ⊢
  induction gs with
  | nil => contradiction
  | cons t ts ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp mem with rfl | tail
    · exact Nat.le_max_left ..
    exact Nat.le_trans (ih tail) (Nat.le_max_right ..)

def adjusted (r : Region) : Region :=
  if r.run.first.zero then r else
    let m := width r.run
    {r with disk := r.disk + (r.addr + m - r.disk % m) % m}

theorem residue (v f m : Nat) (pos : 0 < m) :
    (f + (v + m - f % m) % m) % m = v % m := by
  have le : f % m ≤ v + m := Nat.le_trans (Nat.le_of_lt (Nat.mod_lt f pos)) (Nat.le_add_left ..)
  rw [Nat.add_mod_mod,← Nat.mod_add_mod,Nat.add_sub_of_le le,Nat.add_mod_right]

theorem adjusted_congruent (r : Region) (h : ¬r.run.first.zero) :
    (adjusted r).file % width r.run = r.addr % width r.run := by
  have div : page ∣ width r.run := Nat.dvd_of_mod_eq_zero (up_spec _).2.2
  have pos : 0 < width r.run :=
    Nat.lt_of_lt_of_le (by decide : 0 < page) (Nat.le_trans (Nat.le_max_left ..) (up_spec _).1)
  have eq : (adjusted r).disk % width r.run = r.addr % width r.run := by
    rw [adjusted,ite_eq_right h]
    exact residue _ _ _ pos
  have same : (adjusted r).disk % page = r.addr % page := by
    rw [← Nat.mod_mod_of_dvd _ div,eq,Nat.mod_mod_of_dvd _ div]
  have base : (adjusted r).addr = r.addr := by rw [adjusted,ite_eq_right h]; rfl
  have keep : (adjusted r).file = (adjusted r).disk := by
    unfold Region.file
    rw [base,same]
    unfold page
    omega
  rw [keep,eq]

def allocateDeclared : Nat → Nat → List Run → List Region
  | _,_,[] => []
  | n,f,a::as =>
    let r := adjusted ⟨a,n,f⟩
    let next := r.resume as
    r :: allocateDeclared next.1 next.2 as

theorem inventoryDeclared (n f : Nat) (as : List Run) :
    (allocateDeclared n f as).map Region.run = as := by
  induction as generalizing n f with
  | nil => rfl
  | cons a as ih =>
    simp only [allocateDeclared,List.map_cons,ih,List.cons.injEq,and_true]
    unfold adjusted
    split <;> rfl

theorem allocated_congruent {n f : Nat} {as : List Run} {r : Region}
    (mem : r ∈ allocateDeclared n f as) (backed : ¬r.run.first.zero) :
    r.file % width r.run = r.addr % width r.run := by
  induction as generalizing n f with
  | nil => contradiction
  | cons a as ih =>
    rw [allocateDeclared,List.mem_cons] at mem
    rcases mem with rfl | tail
    · let t : Region := ⟨a,n,f⟩
      have run : (adjusted t).run = t.run := by unfold adjusted; split <;> rfl
      have base : (adjusted t).addr = t.addr := by unfold adjusted; split <;> rfl
      change ¬(adjusted t).run.first.zero at backed
      rw [run] at backed
      rw [run,base]
      exact adjusted_congruent t backed
    exact ih tail

theorem allocated_after {n f : Nat} {as : List Run} {r : Region}
    (mem : r ∈ allocateDeclared n f as) : f ≤ r.file := by
  induction as generalizing n f with
  | nil => contradiction
  | cons a as ih =>
    rw [allocateDeclared,List.mem_cons] at mem
    let t := adjusted ⟨a,n,f⟩
    have first : f ≤ t.file := by
      refine Nat.le_trans (m := t.disk) ?_ (Nat.le_add_right ..)
      unfold t adjusted
      split
      · exact Nat.le_refl _
      exact Nat.le_add_right ..
    rcases mem with rfl | tail
    · exact first
    exact Nat.le_trans first (Nat.le_trans (Nat.le_add_right ..)
      (Nat.le_trans (t.advances as).2 (ih tail)))

end LinkReference.ScriptPhdr
