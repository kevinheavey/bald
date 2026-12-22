import LinkPatchWindows

/-! Two adjacent relocation fields are one protected window. The
distinction matters to the comparison policy, which can choose the
gap writer only when there is more than one window. -/
namespace LinkPatch.Union

def add : List Window → Window → List Window
  | [],w => [w]
  | u :: us,w =>
    if u.start ≤ w.start ∧ w.start ≤ u.stop then
      ⟨u.start,max u.stop w.stop⟩ :: us
    else w :: u :: us

def collect (ws : List Window) :=
  ((ws.mergeSort (fun u v => u.start ≤ v.start)).foldl add []).reverse

theorem covers (acc : List Window) (w : Window) (i : Nat) :
    protectedAt (add acc w) i = protectedAt (w :: acc) i := by
  cases acc with
  | nil => rfl
  | cons u us =>
    rw [add]
    split
    · apply Bool.eq_iff_iff.mpr
      simp only [protectedAt,List.any_cons,Bool.or_eq_true,decide_eq_true_eq]
      rw [← or_assoc]
      exact or_congr (by omega) Iff.rfl
    · rfl

private theorem visit (ws acc : List Window) (i : Nat) :
    protectedAt (ws.foldl add acc) i = protectedAt (ws ++ acc) i := by
  induction ws generalizing acc with
  | nil => rfl
  | cons w ws ih =>
    rw [List.foldl_cons,ih]
    have join (xs ys : List Window) :
        protectedAt (xs ++ ys) i = (protectedAt xs i || protectedAt ys i) := by
      simp [protectedAt]
    rw [join,covers]
    simp [protectedAt,Bool.or_left_comm]

theorem exact (ws : List Window) (i : Nat) :
    protectedAt (collect ws) i = protectedAt ws i := by
  have rev (xs : List Window) : protectedAt xs.reverse i = protectedAt xs i := by
    simp [protectedAt]
  rw [collect,rev,visit,List.append_nil]
  apply Bool.eq_iff_iff.mpr
  simp only [protectedAt,List.any_eq_true,List.mem_mergeSort]

def positive (ws : List Window) := ∀ w ∈ ws, w.start < w.stop

private theorem more {acc : List Window} {w : Window} (good : positive acc) (ok : w.start < w.stop) :
    positive (add acc w) := by
  cases acc with
  | nil => simpa [positive,add] using ok
  | cons u us =>
    simp only [positive,List.forall_mem_cons] at good ⊢
    rw [add]
    split
    · exact List.forall_mem_cons.mpr ⟨Nat.lt_of_lt_of_le good.1 (Nat.le_max_left ..),good.2⟩
    · exact List.forall_mem_cons.mpr ⟨ok,List.forall_mem_cons.mpr good⟩

private theorem keep {ws acc : List Window} (good : positive acc) (ok : positive ws) :
    positive (ws.foldl add acc) := by
  induction ws generalizing acc with
  | nil => exact good
  | cons w ws ih =>
    have pair := List.forall_mem_cons.mp ok
    exact ih (more good pair.1) pair.2

theorem nonempty {ws : List Window} (good : positive ws) : positive (collect ws) := by
  intro w mem
  rw [collect,List.mem_reverse] at mem
  apply keep (by simp [positive]) _ w mem
  intro v hit
  exact good v (List.mem_mergeSort.mp hit)

private def before (a b : Window) := a.start ≤ b.start
private def apart (a b : Window) := b.stop < a.start

private theorem strict {ws acc : List Window} (sorted : ws.Pairwise before)
    (seen : positive acc) (ok : positive ws) (spaced : acc.Pairwise apart)
    (next : ∀ a ∈ acc, ∀ b ∈ ws, before a b) : (ws.foldl add acc).Pairwise apart := by
  induction ws generalizing acc with
  | nil => exact spaced
  | cons w ws ih =>
    obtain ⟨head,sorted⟩ := List.pairwise_cons.mp sorted
    obtain ⟨wide,tail⟩ := List.forall_mem_cons.mp ok
    apply ih sorted (more seen wide) tail
    · cases acc with
      | nil => simp [add]
      | cons u us =>
        obtain ⟨front,rest⟩ := List.pairwise_cons.mp spaced
        have first := next u (by simp) w (by simp)
        have left := seen u (by simp)
        rw [add]
        split
        · exact List.pairwise_cons.mpr ⟨front,rest⟩
        · refine List.pairwise_cons.mpr ⟨?_,List.pairwise_cons.mpr ⟨front,rest⟩⟩
          unfold before at first
          intro v m
          unfold apart
          rcases List.mem_cons.mp m with rfl | m
          · omega
          have less := front v m
          unfold apart at less
          omega
    · intro a ha b hb
      have later := head b hb
      have old (x) (hx : x ∈ acc) := next x hx b (List.mem_cons_of_mem _ hb)
      cases acc with
      | nil => simp [add] at ha; exact ha ▸ later
      | cons u us =>
        rw [add] at ha
        split at ha
        · rcases List.mem_cons.mp ha with rfl | h
          · exact old u (by simp)
          · exact old a (List.mem_cons_of_mem _ h)
        · rcases List.mem_cons.mp ha with rfl | h
          · exact later
          · exact old a h

theorem separated {ws : List Window} (ok : positive ws) :
    (collect ws).Pairwise (fun a b => a.stop < b.start) := by
  have sorted := List.pairwise_mergeSort (le := fun a b : Window => decide (a.start ≤ b.start))
    (by simp only [decide_eq_true_eq]; intros; omega)
    (by simp only [Bool.or_eq_true,decide_eq_true_eq]; intros; omega) ws
  rw [collect,List.pairwise_reverse]
  apply strict _ (by simp [positive]) _ (by simp) (by simp)
  · simpa only [decide_eq_true_eq] using! sorted
  · intro w m
    exact ok w (List.mem_mergeSort.mp m)

end LinkPatch.Union
