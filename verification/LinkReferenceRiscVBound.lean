import LinkReferenceRiscVOptimize
import LinkReferenceTables

/-! Shortening more instructions cannot increase the size after ALIGN.
A mask closed under the reservations already processed includes all
earlier edits in the same section whenever it includes a reservation. -/
namespace LinkReference.RiscV
open Arch LinkObjects LinkPlan Relr.Elf RelaxSearch

theorem needed_exact (address k : Nat) (pos : 0 < k) :
    needed address k < k ∧ (address + needed address k) % k = 0 := by
  refine ⟨Nat.mod_lt _ pos,?_⟩
  rw [needed,Nat.add_mod_mod,Nat.add_mod]
  have lt := Nat.mod_lt address pos
  by_cases z : address % k = 0
  · simp [z]
  rw [Nat.mod_eq_of_lt (show k - address % k < k by omega)]
  rw [Nat.add_sub_of_le (by omega),Nat.mod_self]

private theorem rounded {x y k : Nat} (le : x ≤ y) (pos : 0 < k) :
    x + needed x k ≤ y + needed y k := by
  obtain ⟨lt,a⟩ := needed_exact x k pos
  have b := (needed_exact y k pos).2
  apply Nat.le_of_not_gt
  intro gt
  have dvd := Nat.dvd_sub (Nat.dvd_of_mod_eq_zero a) (Nat.dvd_of_mod_eq_zero b)
  have := Nat.le_of_dvd (by omega) dvd
  omega

private theorem pad_mono (r : Fixup) {x y : Nat} (le : x ≤ y) :
    x + (r.width - needed (r.offset - x) (boundary r.width)) ≤
    y + (r.width - needed (r.offset - y) (boundary r.width)) := by
  have := rounded (show r.offset - y ≤ r.offset - x by omega)
    (show 0 < boundary r.width by unfold boundary; exact Nat.pow_pos (by decide))
  omega

private def earlier (r t : Fixup) :=
  t.owner == r.owner && t.offset + t.width ≤ r.offset

private def weight (keep : Fixup → Bool) (es : List Edit) :=
  saving (es.filter fun e => keep e.site)

private def Closed (previous : List Fixup) (keep : Fixup → Bool) :=
  ∀ r ∈ previous, keep r → ∀ t, earlier r t → keep t

private def Ahead (previous : List Fixup) (xs ys : List Edit) :=
  ∀ keep, Closed previous keep → weight keep xs ≤ weight keep ys

private theorem weight_cons (keep : Fixup → Bool) (e : Edit) (es : List Edit) :
    weight keep (e::es) = (if keep e.site then e.saving else 0) + weight keep es := by
  by_cases h : keep e.site <;> simp [weight,saving,h]

private theorem split_weight (keep : Fixup → Bool) (r : Fixup) (es : List Edit)
    (all : ∀ t, earlier r t → keep t) :
    weight keep es = weight (earlier r) es + weight (fun t => keep t && !earlier r t) es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [weight_cons,ih]
    by_cases h : earlier r e.site
    · simp [h,all _ h,Nat.add_assoc]
    simp [h]
    omega

private theorem advance {previous xs ys} (le : Ahead previous xs ys) (r : Fixup)
    (after : ∀ t ∈ previous, separate t r) :
    Ahead (r::previous) (padEdit xs r::xs) (padEdit ys r::ys) := by
  intro keep closed
  have old : Closed previous keep := fun q mem => closed q (by simp [mem])
  simp only [weight_cons,show ∀ es, (padEdit es r).site = r from fun _ => rfl]
  by_cases h : keep r
  · have pre : Closed previous (earlier r) := by
      intro q _ qyes t tyes
      simp only [earlier,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at *
      exact ⟨tyes.1.trans qyes.1,by omega⟩
    have rest : Closed previous (fun t => keep t && !earlier r t) := by
      intro q mem qyes t tyes
      have apart := after q mem
      obtain ⟨yes,no⟩ := Bool.and_eq_true_iff.mp qyes
      refine Bool.and_eq_true_iff.mpr ⟨old q mem yes t tyes,?_⟩
      simp [earlier,separate] at apart no tyes ⊢
      omega
    have parts := split_weight keep r
    have all := closed r (by simp) h
    rw [ite_eq_left h,ite_eq_left h,parts xs all,parts ys all]
    have beforeLe := pad_mono r (le _ pre)
    have restLe := le _ rest
    change r.width - needed (r.offset - weight (earlier r) xs) (boundary r.width) + _ ≤
      r.width - needed (r.offset - weight (earlier r) ys) (boundary r.width) + _
    omega
  simp only [ite_eq_right h,Nat.zero_add]
  exact le keep old

private theorem ordered_pads {rows : List Fixup} (sorted : rows.Pairwise separate)
    {previous xs ys} (le : Ahead previous xs ys)
    (after : ∀ t ∈ previous, ∀ r ∈ rows, separate t r) :
    saving (forecast rows xs) ≤ saving (forecast rows ys) := by
  induction rows generalizing previous xs ys with
  | nil =>
    have all := le (fun _ => true) (by simp [Closed])
    have yes (es : List Edit) : weight (fun _ => true) es = saving es := by
      unfold weight
      rw [List.filter_eq_self.mpr (by intros; rfl)]
    simpa [forecast,yes] using all
  | cons r rows ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp sorted
    refine ih tail (advance le r (fun t h => after t h r (by simp))) ?_
    intro t mem u hu
    rcases List.mem_cons.mp mem with rfl | old
    · exact first u hu
    exact after t old u (by simp [hu])

private theorem at_site {e : Edit} {o : Option Edit} (mem : o ∈ e.alternatives)
    (keep : Fixup → Bool) (acc : List Edit) :
    weight keep (add o acc) ≤ weight keep (e::acc) := by
  unfold Edit.alternatives at mem
  split at mem
  · rename_i chosen
    simp at chosen mem
    rcases mem with rfl|rfl|rfl <;> simp [add,weight_cons,Edit.saving] <;> split <;> omega
  split at mem
  · rename_i chosen
    simp at chosen mem
    rcases mem with rfl|rfl|rfl <;> simp [add,weight_cons,Edit.saving] <;> split <;> omega
  simp at mem
  rcases mem with rfl|rfl <;> simp [add,weight_cons]

private theorem choices_le {remaining acc es} (plan : Plan Edit.alternatives remaining acc es)
    (keep : Fixup → Bool) : weight keep es ≤ weight keep (remaining ++ acc) := by
  induction plan with
  | leaf => exact Nat.le_refl _
  | @step o e rows acc result mem _ ih =>
    refine Nat.le_trans ih ?_
    have cat (xs ys) : weight keep (xs ++ ys) = weight keep xs + weight keep ys := by
      simp [weight,List.filter_append,saving,List.sum_append]
    rw [cat,List.cons_append,weight_cons,cat]
    have h := at_site mem keep acc
    rw [weight_cons] at h
    omega

theorem forecast_bound {rows : List Fixup} (order : rows.Pairwise separate)
    {remaining acc es} (plan : Plan Edit.alternatives remaining acc es) :
    saving (forecast rows es) ≤ saving (forecast rows (remaining ++ acc)) ∧
    saving es ≤ saving (remaining ++ acc) := by
  have le : Ahead [] es (remaining ++ acc) := fun keep _ => choices_le plan keep
  exact ⟨ordered_pads order le (by simp),ordered_pads (rows := []) (by simp) le (by simp)⟩

theorem pad_result {j rs rows es result} (ok : applyPads j rs rows es = .ok result) :
    result = forecast rows es := by
  induction rows generalizing es with
  | nil => cases ok; rfl
  | cons r rows ih =>
    rw [applyPads] at ok
    split at ok <;> try contradiction
    obtain ⟨_,_,step⟩ := bind_read ok
    obtain ⟨_,_,step⟩ := bind_read step
    obtain ⟨_,_,step⟩ := bind_read step
    exact ih step

end LinkReference.RiscV
