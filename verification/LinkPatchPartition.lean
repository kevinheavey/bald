import LinkPatchSchedule

/-! The parallel path sorts all nonempty destinations, tests adjacent
ranges and sums only the bytes the window copies will actually write. -/
namespace LinkPatch.Partition
open Parallel Relr.Store

def holes (ws : List Window) := (ws.map fun w => w.stop - w.start).sum

def volume (ws : List Write) := (ws.map fun w => w.bytes.length).sum

def work (ops : List Copy) := (ops.map fun c => c.input.length - holes c.windows).sum

private theorem gapSize (base : Nat) (input : List Nat) {lo hi : Nat} (ok : hi ≤ input.length) :
    volume (gap base input lo hi) = hi - lo := by
  unfold gap
  split <;> simp [volume] <;> omega

private theorem tally (base : Nat) (input : List Nat) {pos ws}
    (safe : valid input.length pos ws) :
    volume (copies base input pos ws) + holes ws + pos = input.length := by
  induction ws generalizing pos with
  | nil =>
    have le : pos ≤ input.length := of_decide_eq_true safe
    rw [copies,gapSize _ _ (Nat.le_refl _)]
    simp [holes,le]
  | cons w ws ih =>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at safe
    have rest := ih safe.2
    rw [copies,show ∀ a b, volume (a ++ b) = volume a + volume b by
      intros; simp [volume],gapSize _ _ (by omega)]
    simp only [holes,List.map_cons,List.sum_cons] at rest ⊢
    omega

theorem measure {c : Copy} (safe : valid c.input.length 0 c.windows) :
    volume c.writes + holes c.windows = c.input.length := by
  simpa [Copy.writes] using tally c.base c.input safe

theorem workload {n ops} (ok : prepare n ops) :
    work ops = volume (ops.flatMap Copy.writes) := by
  have all := (checked ok).1
  clear ok
  induction ops with
  | nil => rfl
  | cons c cs ih =>
    have next := ih (fun x m => all x (List.mem_cons_of_mem c m))
    have head := measure (all c List.mem_cons_self).2.1
    simp only [work,volume,List.flatMap_cons,List.map_append,List.map_cons,
      List.sum_append,List.sum_cons] at next head ⊢
    omega

def finish (c : Copy) := c.base + c.input.length

def Sorted (cs : List Copy) := cs.Pairwise (fun x y => x.base ≤ y.base)

def neighbors : List Copy → Bool
  | x::y::xs => finish x ≤ y.base && neighbors (y::xs)
  | _ => true

theorem adjacent {xs : List Copy} :
    neighbors xs ↔ xs.Pairwise (fun x y => finish x ≤ y.base) := by
  match xs with
  | [] => simp [neighbors]
  | [_] => simp [neighbors]
  | x::y::xs =>
    rw [neighbors,Bool.and_eq_true,decide_eq_true_eq,adjacent (xs := y::xs),
      List.pairwise_cons (a := x)]
    constructor
    · rintro ⟨ok,pairs⟩
      refine ⟨?_,pairs⟩
      intro z mem
      rcases List.mem_cons.mp mem with rfl | tail
      · exact ok
      have later := (List.pairwise_cons.mp pairs).1 z tail
      unfold finish at later
      omega
    · exact fun h => ⟨h.1 y List.mem_cons_self,h.2⟩
termination_by xs.length

theorem sorted {ops cs : List Copy} (perm : cs.Perm (tasks ops)) (order : Sorted cs) :
    neighbors cs ↔ (tasks ops).Pairwise Separated := by
  rw [adjacent,← perm.pairwise_iff (R := Separated) (fun h => Or.symm h)]
  constructor
  · exact List.Pairwise.imp (fun le => .inl le)
  intro pair
  apply List.Pairwise.imp_of_mem _ (order.and pair)
  intro x y hx hy h
  have nonempty : y.input ≠ [] := by
    simpa using (List.mem_filter.mp (perm.mem_iff.mp hy)).2
  have pos := List.length_pos_iff.mpr nonempty
  unfold finish
  simp only [Separated] at h
  omega

def Ordered (cs onOps : List Copy) :=
  cs.Perm (tasks onOps) ∧ Sorted cs

def arrange (ops : List Copy) := (tasks ops).mergeSort (fun x y => x.base ≤ y.base)

theorem arranged (ops : List Copy) : Ordered (arrange ops) ops := by
  refine ⟨List.mergeSort_perm ..,?_⟩
  have pairs := List.pairwise_mergeSort (le := fun (x y : Copy) => decide (x.base ≤ y.base))
    (by simp only [decide_eq_true_eq]; intros; omega)
    (by simp only [Bool.or_eq_true,decide_eq_true_eq]; intros; omega) (tasks ops)
  simpa only [Sorted,arrange,decide_eq_true_eq] using pairs

def pool (inPool : Bool) (threads : Nat) (ops : List Copy) :=
  decide (32 ≤ ops.length) && inPool && decide (2 ≤ threads)

def eligible (inPool : Bool) (threads : Nat) (exactWindows : Bool) (ops : List Copy) :=
  pool inPool threads ops && exactWindows &&
  decide (32 ≤ (tasks ops).length ∧ 4194304 ≤ work ops)

theorem threshold {n : Nat} {ops : List Copy} (pass : prepare n ops) (here : Bool) (k : Nat)
    (allWindows : Bool) :
    eligible here k allWindows ops ↔ here ∧ 2 ≤ k ∧ allWindows ∧
      32 ≤ (tasks ops).length ∧ 4194304 ≤ volume (ops.flatMap Copy.writes) := by
  have count : (tasks ops).length ≤ ops.length := List.length_filter_le ..
  simp only [eligible,pool,Bool.and_eq_true,decide_eq_true_eq,workload pass]
  constructor
  · exact fun h => ⟨h.1.1.1.2,h.1.1.2,h.1.2,h.2⟩
  · exact fun h => ⟨⟨⟨⟨by omega,h.1⟩,h.2.1⟩,h.2.2.1⟩,h.2.2.2⟩

end LinkPatch.Partition
