import LinkReferenceMixedProofs
import LinkResolveArchives

/-! The reference's searches of a group are the passes of
`LinkResolveArchives`, so they load the members that fit the order of the
visits. The group has no other group in it. -/
namespace LinkReference.Sequence.Mixed
open LinkResolve
set_option maxHeartbeats 800000

def Batch.shelf (b : Batch) : Shelf := ⟨b.required,b.rows⟩

open Classical in
/-- What is left of a batch: nothing of a file that was read, and the members that are not loaded. -/
private noncomputable def view (first : Bool) (live : List Object) (b : Batch) : Batch :=
  if b.required then (if first then b else {b with rows := []}) else {b with rows := b.rows.filter (· ∉ live)}

private theorem erased_all {xs pool : List Object} (once : pool.Nodup) :
    xs.foldl (fun pool o => pool.erase o) pool = pool.filter (fun o => decide (o ∉ xs)) := by
  induction xs generalizing pool with
  | nil => exact (List.filter_eq_self.mpr (by simp)).symm
  | cons x xs ih =>
    rw [List.foldl_cons,once.erase_eq_filter,ih (once.filter _),List.filter_filter]
    refine List.filter_congr fun o _ => ?_
    by_cases h : o = x <;> simp [h]

open Classical in
private theorem once_eq {first : Bool} {live before : List Object} {b : Batch} (nodup : b.rows.Nodup)
    (same : ∀ o ∈ b.rows, o ∈ before ↔ o ∈ live) :
    once live (view first before b) = (look first live b.shelf,view false (look first live b.shelf) b) := by
  cases kind : b.required with
  | true => cases first <;> simp [once,view,look,Batch.shelf,kind]
  | false =>
    have eq : b.rows.filter (· ∉ before) = b.rows.filter (· ∉ live) := List.filter_congr fun o m => by simp [same o m]
    simp only [once,view,look,Batch.shelf,kind,Bool.false_eq_true,ite_false,search,eq]
    obtain ⟨xs,out,_⟩ := ((select_exact ⟨live,b.rows.filter (· ∉ live),.gnu⟩ _).mp rfl).run.asked
    simp only at out
    rw [out,List.drop_left,erased_all (nodup.filter _),List.filter_filter]
    refine Prod.ext rfl ?_
    simp only [Batch.mk.injEq,true_and]
    exact List.filter_congr fun o _ => by simp [Bool.and_comm]

private theorem look_source {first : Bool} {live : List Object} {b : Shelf} {o : Object} (h : o ∈ look first live b) :
    o ∈ live ∨ o ∈ b.rows := by
  unfold look at h
  split at h
  · split at h
    · simpa using h
    · exact .inl h
  · exact (((select_exact ⟨live,_,.gnu⟩ _).mp rfl).run.keeps.2 o h).imp id fun m => (List.mem_filter.mp m).1

private theorem round_source {first : Bool} (bs : List Shelf) : ∀ {live : List Object} {o : Object}, o ∈ round first live bs →
    o ∈ live ∨ ∃ b ∈ bs, o ∈ b.rows := by
  induction bs with
  | nil => exact fun h => .inl h
  | cons b bs ih =>
    intro live o h
    rcases ih h with h | ⟨c,m,h⟩
    · exact (look_source h).imp id fun h => ⟨b,by simp,h⟩
    · exact .inr ⟨c,by simp [m],h⟩

private theorem view_congr {first : Bool} {l m : List Object} {b : Batch} (same : ∀ o ∈ b.rows, o ∈ l ↔ o ∈ m) :
    view first l b = view first m b := by
  unfold view
  split
  · rfl
  · congr 1; exact List.filter_congr fun o h => by simp [same o h]

/-- One pass of the reference. -/
private theorem across_eq {n : Nat} {first : Bool} {before : List Object} (bs : List Batch) : ∀ (live : List Object),
    (bs.flatMap Batch.rows).Nodup → (∀ b ∈ bs, ∀ o ∈ b.rows, o ∈ before ↔ o ∈ live) →
    across (pass n) live (bs.map fun b => .leaf (view first before b)) =
      (round first live (bs.map Batch.shelf),
        bs.map fun b => .leaf (view false (round first live (bs.map Batch.shelf)) b)) := by
  induction bs with
  | nil => intro live _ _; rfl
  | cons b bs ih =>
    intro live nodup same
    rw [List.flatMap_cons] at nodup
    obtain ⟨n1,n2,apart⟩ := List.nodup_append.mp nodup
    have leaf : pass n live (.leaf (view first before b)) =
        (look first live b.shelf,.leaf (view false (look first live b.shelf) b)) := by
      have : pass n live (.leaf (view first before b)) =
          ((once live (view first before b)).1,.leaf (once live (view first before b)).2) := by cases n <;> rfl
      rw [this,once_eq n1 (same b (by simp))]
    have rest := ih (look first live b.shelf) n2 fun c m o ho => by
      rw [same c (by simp [m]) o ho]
      refine ⟨fun h => ?_,fun h => (look_source h).resolve_right fun h => apart o h o (List.mem_flatMap.mpr ⟨c,m,ho⟩) rfl⟩
      exact (look_grows first live b.shelf) o h
    simp only [List.map_cons,across,leaf,rest]
    refine Prod.ext rfl ?_
    simp only [List.cons.injEq,Tree.leaf.injEq]
    refine ⟨view_congr fun o ho => ⟨fun h => round_grows first (look first live b.shelf) (bs.map Batch.shelf) o h,fun h => ?_⟩,rfl⟩
    refine (round_source (live := look first live b.shelf) (bs.map Batch.shelf) h).resolve_right fun ⟨c,m,hc⟩ => ?_
    obtain ⟨e,me,rfl⟩ := List.mem_map.mp m
    exact apart o ho o (List.mem_flatMap.mpr ⟨e,me,hc⟩) rfl

private theorem leaves_leaf (bs : List Batch) (f : Batch → Batch) : rows (bs.map fun b => .leaf (f b)) = bs.flatMap fun b => (f b).rows := by
  induction bs with
  | nil => rfl
  | cons b bs ih => rw [List.map_cons,rows_cons,ih]; simp [rows,Tree.leavesAll,Tree.leaves]

/-- With enough steps the reference goes on until a pass adds nothing. -/
private theorem pass_eq {bs : List Batch} (nodup : (bs.flatMap Batch.rows).Nodup) (n : Nat) : ∀ (first : Bool) (live : List Object),
    (rows (bs.map fun b => .leaf (view first live b))).length ≤ n →
    ∃ result, Passes (bs.map Batch.shelf) first live result ∧
      pass (n+1) live (.group (bs.map fun b => .leaf (view first live b))) = (result,.group (bs.map fun b => .leaf (view false result b))) := by
  induction n using Nat.strongRecOn with | _ n ih =>
  intro first live few
  have one := across_eq (n := n) (first := first) (before := live) bs live nodup fun _ _ _ _ => .rfl
  obtain ⟨more,grown⟩ := round_prefix first (bs.map Batch.shelf) live
  have count := (across_ok (pass_ok n) live (bs.map fun b => .leaf (view first live b))).2.1.length_eq
  simp only [one,List.length_append] at count
  by_cases same : (round first live (bs.map Batch.shelf)).length = live.length
  · have stop : round first live (bs.map Batch.shelf) = live := by
      rw [grown,List.length_append] at same
      rw [grown,List.eq_nil_of_length_eq_zero (by omega : more.length = 0),List.append_nil]
    refine ⟨live,.stop stop,?_⟩
    simp only [pass,one,same,beq_self_eq_true,ite_true]
    rw [stop]
  · have more_ : live.length < (round first live (bs.map Batch.shelf)).length := by
      have := congrArg List.length grown
      rw [List.length_append] at this
      omega
    obtain ⟨m,rfl⟩ : ∃ m, n = m + 1 := ⟨n-1,by omega⟩
    obtain ⟨result,passes,run⟩ := ih m (by omega) false (round first live (bs.map Batch.shelf)) (by omega)
    refine ⟨result,.more passes,?_⟩
    rw [← run]
    conv => lhs; unfold pass
    simp only [one]
    rw [ite_eq_right_iff.mpr (fun h => (same (by simpa using h)).elim)]

/-- A group of the reference, with files and archives in any order, is
searched in passes. -/
theorem finish_passes {start : List Object} {bs : List Batch} (nodup : (bs.flatMap Batch.rows).Nodup)
    (apart : ∀ o ∈ start, o ∉ bs.flatMap Batch.rows) :
    Passes (bs.map Batch.shelf) true start (finish .gnu start (bs.map .leaf)).live := by
  have fresh : bs.map (Tree.leaf (α := Batch)) = bs.map fun b => .leaf (view true start b) := by
    refine List.map_congr_left fun b m => congrArg _ ?_
    unfold view
    split
    · rfl
    · have : b.rows.filter (fun o => decide (o ∉ start)) = b.rows := List.filter_eq_self.mpr fun o h => by
        simpa using fun s => apart o s (List.mem_flatMap.mpr ⟨b,m,h⟩)
      cases b; simpa using this.symm
  obtain ⟨k,enough,steps_⟩ : ∃ k, (rows (bs.map (Tree.leaf (α := Batch)))).length ≤ k ∧ steps (bs.map .leaf) = k + 1 := by
    refine ⟨steps (bs.map .leaf) - 1,?_,?_⟩ <;>
    · have : (rows (bs.map (Tree.leaf (α := Batch)))).length + 2 ≤ steps (bs.map .leaf) := by
        unfold steps; exact Nat.le_mul_of_pos_right _ (by omega)
      omega
  rw [fresh] at enough
  obtain ⟨result,passes,run⟩ := pass_eq nodup k true start enough
  have settled : Settled .gnu result (rows [.group (bs.map fun b => .leaf (view false result b))]) := by
    intro d ask hard y my offer
    rw [group_rows,leaves_leaf] at my
    obtain ⟨b,m,my⟩ := List.mem_flatMap.mp my
    cases kind : b.required with
    | true => simp [view,kind] at my
    | false =>
      simp only [view,kind,Bool.false_eq_true,ite_false] at my
      exact passes.settled b.shelf (List.mem_map_of_mem m) kind d ask hard y (List.mem_filter.mp my).1 offer
  have whole : (finish .gnu start (bs.map .leaf)).live = result := by
    simp only [finish,beq_self_eq_true,ite_true,steps_]
    rw [fresh,run]
    simp only [search]
    exact select_settled settled
  rw [whole]
  exact passes

/-- So it loads the members that fit the order of the visits. -/
theorem finish_fits {start xs : List Object} {bs : List Batch} (fits : Fits start (bs.map Batch.shelf) xs) (o : Object) :
    o ∈ (finish .gnu start (bs.map .leaf)).live ↔ Loaded start (bs.map Batch.shelf) xs o := by
  have flat : (bs.map Batch.shelf).flatMap Shelf.rows = bs.flatMap Batch.rows := by simp [List.flatMap_map,Batch.shelf]
  have distinct := fits.distinct
  rw [flat] at distinct
  exact (finish_passes distinct.1 distinct.2).exact fits o

#print axioms finish_fits
end LinkReference.Sequence.Mixed
