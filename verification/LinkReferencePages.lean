import LinkReferenceRuns

/-! Multiple LOADs can use the same page when remapping preserves
the earlier bytes. A zero-file-size LOAD cannot do that. -/
namespace LinkReference.Packing.Region

def Shared (r t : Region) :=
  r.perm = t.perm ∧ r.backed = r.stop ∧ t.addr < t.backed ∧
    r.file + t.addr = t.file + r.addr

instance (r t : Region) : Decidable (Shared r t) := by unfold Shared; infer_instance

def Separated (r t : Region) :=
  r.stop ≤ t.addr ∧ r.fileStop ≤ t.file ∧ (up r.stop ≤ t.addr ∨ Shared r t)

theorem Separated.trans {r s t : Region} (x : Separated r s) (y : Separated s t) :
    Separated r t := by
  have mid := Nat.le_trans s.extents.2.1 s.extents.2.2
  have disks : s.file ≤ s.fileStop := Nat.le_add_right ..
  refine ⟨Nat.le_trans x.1 (Nat.le_trans mid y.1),
    Nat.le_trans x.2.1 (Nat.le_trans disks y.2.1),?_⟩
  rcases x.2.2 with hx | hx
  · exact .inl (Nat.le_trans hx (Nat.le_trans mid y.1))
  rcases y.2.2 with hy | hy
  · have ordered := Nat.le_trans x.1 mid
    exact .inl (Nat.le_trans (Nat.mul_le_mul_right 4096
      (Nat.div_le_div_right (Nat.add_le_add_right ordered 4095))) hy)
  refine .inr ⟨hx.1.trans hy.1,hx.2.1,hy.2.2.1,?_⟩
  have left := hx.2.2.2
  have right := hy.2.2.2
  clear x y hx hy mid disks
  omega

/-- Share only for a requested address inside the final page of this
region. A failed test takes the usual page-aligned path. Placement
then rejects the script if its address cannot be respected. -/
def resume (r : Region) (next : List Run) : Nat × Nat :=
  let fresh := (up r.stop,up r.fileStop)
  match next with
  | [] => fresh
  | a::_ =>
    let t : Region := ⟨a,r.stop,r.fileStop⟩
    if a.first.requested.isSome && t.addr < up r.stop && decide (Shared r t) then
      (r.stop,r.fileStop)
    else fresh

theorem advances (r : Region) (next : List Run) :
    r.stop ≤ (r.resume next).1 ∧ r.fileStop ≤ (r.resume next).2 := by
  cases next <;> simp only [resume]
  · exact ⟨(up_spec _).1,(up_spec _).1⟩
  split
  · exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  exact ⟨(up_spec _).1,(up_spec _).1⟩

theorem step (r : Region) (a : Run) (as : List Run) :
    let cur := r.resume (a::as)
    Separated r ⟨a,cur.1,cur.2⟩ := by
  intro cur
  let t : Region := ⟨a,cur.1,cur.2⟩
  have bounds := r.advances (a::as)
  refine ⟨Nat.le_trans bounds.1 t.extents.1,Nat.le_trans bounds.2 (Nat.le_add_right ..),?_⟩
  simp only [cur,resume]
  split
  · rename_i h
    exact .inr (of_decide_eq_true ((Bool.and_eq_true ..).mp h).2)
  exact .inl (locate_spec (up r.stop) a.first).1

end LinkReference.Packing.Region
