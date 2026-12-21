import LinkPatchRelax

/-! A cursor implementation can subtract the counts of preceding
deletions. Show that this gives exactly the rank in the compacted
input, including after adjacent deletions inside a merged window. -/
namespace LinkPatch.Relax
open Relr.Store

def removed (ds : Cuts) (pos : Nat) :=
  (ds.map fun d => if d.stop ≤ pos then d.stop - d.start else 0).sum

private def partialCount (ds : Cuts) (pos : Nat) :=
  (ds.map fun d => min (pos - d.start) (d.stop - d.start)).sum

variable {n pos i : Nat} {ds : Cuts}

private theorem ahead (sorted : valid n pos ds) (lt : i < pos) :
    protectedAt ds i = false := by
  induction ds generalizing pos with
  | nil => rfl
  | cons d ds ih =>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at sorted
    simpa [protectedAt,show ¬ d.start ≤ i by omega] using ih sorted.2 (by omega)

private theorem count_step (sorted : valid n pos ds) (i : Nat) :
    partialCount ds (i+1) =
      partialCount ds i + if protectedAt ds i then 1 else 0 := by
  induction ds generalizing pos with
  | nil => rfl
  | cons d ds ih =>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at sorted
    have step := ih sorted.2
    simp only [partialCount,List.map_cons,List.sum_cons] at step ⊢
    by_cases h : d.start ≤ i ∧ i < d.stop
    · have rest := ahead sorted.2 h.2
      rw [rest,ite_eq_right Bool.false_ne_true] at step
      have here : protectedAt (d::ds) i :=
        List.any_eq_true.mpr ⟨d,List.mem_cons_self,decide_eq_true h⟩
      rw [ite_eq_left here]
      omega
    · have skip : protectedAt (d::ds) i = protectedAt ds i := by simp [protectedAt,h]
      rw [skip,step]
      omega

private theorem counted (sorted : valid n pos ds) (i : Nat) :
    rank ds i + partialCount ds i = i := by
  induction i with
  | zero =>
    clear sorted
    induction ds <;> simp_all [zero,partialCount]
  | succ i ih =>
    rw [count_step sorted]
    have step : rank ds (i+1) = rank ds i + if protectedAt ds i then 0 else 1 := by
      cases h : protectedAt ds i <;> simp [rank,keep,List.range_succ,List.filter_append,h]
    rw [step]
    split <;> omega

private theorem whole (survives : protectedAt ds i = false) :
    partialCount ds i = removed ds i := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro d mem
  have h : ¬ (d.start ≤ i ∧ i < d.stop) := by
    intro inside
    have here : protectedAt ds i := List.any_eq_true.mpr ⟨d,mem,decide_eq_true inside⟩
    simp [survives] at here
  split <;> omega

theorem offset (sorted : valid n pos ds) (survives : protectedAt ds i = false) :
    rank ds i = i - removed ds i := by
  have h := counted sorted i
  rw [whole survives] at h
  omega

/-- At a gap boundary even a deletion beginning exactly there
has not yet removed a byte. The cursor counts just the spent prefix. -/
theorem border {spent rest : Cuts} (sorted : valid n pos ds) (split : ds = spent ++ rest)
    (lo : ∀ d ∈ spent, d.stop ≤ i) (hi : ∀ d ∈ rest, i ≤ d.start) :
    rank ds i + (spent.map fun d => d.stop-d.start).sum = i := by
  have count := counted sorted i
  have amount : partialCount ds i = (spent.map fun d => d.stop-d.start).sum := by
    rw [split,partialCount,List.map_append,List.sum_append]
    have prefixCount :
        spent.map (fun d => min (i-d.start) (d.stop-d.start)) =
          spent.map (fun d => d.stop-d.start) := by
      apply List.map_congr_left
      exact fun d mem => Nat.min_eq_right (Nat.sub_le_sub_right (lo d mem) _)
    have suffixCount : (rest.map fun d => min (i-d.start) (d.stop-d.start)).sum = 0 := by
      clear split
      induction rest with
      | nil => rfl
      | cons d rest ih =>
        simp only [List.forall_mem_cons] at hi
        simp [Nat.sub_eq_zero_of_le hi.1,ih hi.2]
    rw [prefixCount,suffixCount,Nat.add_zero]
  rwa [amount] at count

theorem size (sorted : valid n pos ds) :
    rank ds n + (ds.map fun d => d.stop-d.start).sum = n := by
  have h := counted sorted n
  have bound : ∀ d ∈ ds, d.stop ≤ n := by
    clear h
    induction ds generalizing pos with
    | nil => simp
    | cons d ds ih =>
      simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at sorted
      exact List.forall_mem_cons.mpr ⟨sorted.1.2.2,ih sorted.2⟩
  have all : partialCount ds n = (ds.map fun d => d.stop-d.start).sum := by
    apply congrArg List.sum
    exact List.map_congr_left fun d mem => Nat.min_eq_right (Nat.sub_le_sub_right (bound d mem) _)
  rwa [all] at h

theorem remapped {c : Copy} (ok : admits c ds) :
    valid (reduce c ds).input.length 0 (reduce c ds).windows := by
  have win := (Bool.and_eq_true ..).mp ((Bool.and_eq_true ..).mp ok).1
  rw [reduce,length]
  exact ordered ds win.1

/-- Every surviving byte comes from the same side of the copy at
its true output coordinate. A deletion must be inside a protected
window, so `outside` supplies survival for every ordinary byte. -/
theorem byte {c : Copy} (ok : admits c ds) (f : File) (h : i < c.input.length)
    (live : protectedAt ds i = false) :
    queue f (reduce c ds).writes (c.base+(i-removed ds i)) =
      if protectedAt c.windows i then f (c.base+(i-removed ds i)) else c.input[i] := by
  have cuts := ((Bool.and_eq_true ..).mp ((Bool.and_eq_true ..).mp ok).1).2
  have fit : rank ds i < (thin ds c.input).length := by
    rw [length]
    exact strict live h
  have eq := kept live h
  rw [List.getElem?_eq_getElem fit,Option.some.injEq] at eq
  rw [← offset cuts live]
  have hit := LinkPatch.byte f c.base (thin ds c.input) (remapped ok) _ fit
  simpa only [reduce,Copy.writes,protects c.windows live,Nat.not_lt_zero,false_or,eq] using hit

end LinkPatch.Relax
