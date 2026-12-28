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
  rw [Nat.mod_eq_of_lt (Nat.sub_lt pos (Nat.pos_of_ne_zero z))]
  rw [Nat.add_sub_of_le (Nat.le_of_lt lt),Nat.mod_self]

private theorem rounded {x y k : Nat} (le : x ≤ y) (pos : 0 < k) :
    x + needed x k ≤ y + needed y k := by
  obtain ⟨lt,a⟩ := needed_exact x k pos
  have b := (needed_exact y k pos).2
  apply Nat.le_of_not_gt
  intro gt
  have dvd := Nat.dvd_sub (Nat.dvd_of_mod_eq_zero a) (Nat.dvd_of_mod_eq_zero b)
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt gt) dvd
  omega

/-- Limited padding also ends no earlier when it starts later. Past the
limit it ends where it starts. Any later start before the boundary needs
less padding, so it is within the limit too. -/
private theorem reserved_mono (r : Fixup) {x y : Nat} (width : Nat) (le : x ≤ y) :
    x + reserved r x width ≤ y + reserved r y width := by
  have pos : 0 < boundary width := by unfold boundary; exact Nat.pow_pos (by decide)
  have next := rounded le pos
  have back : y ≤ x + needed x (boundary width) →
      y + needed y (boundary width) ≤ x + needed x (boundary width) := by
    intro within
    have h := rounded within pos
    have zero : needed (x + needed x (boundary width)) (boundary width) = 0 := by
      have exact := (needed_exact x (boundary width) pos).2
      rw [needed,exact,Nat.sub_zero,Nat.mod_self]
    rwa [zero,Nat.add_zero] at h
  simp only [reserved,Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq]
  split
  · exact Nat.le_trans le (Nat.le_add_right ..)
  split
  · rename_i unlimited limited
    by_cases within : y ≤ x + needed x (boundary width)
    · have smaller := Nat.le_of_add_le_add_left (Nat.le_trans (Nat.add_le_add_right le _) (back within))
      exact False.elim (unlimited ⟨limited.1,Nat.lt_of_lt_of_le limited.2 smaller⟩)
    exact Nat.le_of_not_ge within
  exact next

private theorem pad_mono (r : Fixup) {x y : Nat} (le : x ≤ y) :
    x + (r.width - reserved r (r.offset - x) r.width) ≤
    y + (r.width - reserved r (r.offset - y) r.width) := by
  have := reserved_mono r r.width (Nat.sub_le_sub_left le r.offset)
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
    simp [h,Nat.add_left_comm]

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
      exact ⟨tyes.1.trans qyes.1,Nat.le_trans tyes.2 (Nat.le_trans (Nat.le_add_right ..) qyes.2)⟩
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
    change r.width - reserved r (r.offset - weight (earlier r) xs) r.width + _ ≤
      r.width - reserved r (r.offset - weight (earlier r) ys) r.width + _
    rw [Nat.add_left_comm,Nat.add_left_comm _ (weight (earlier r) ys),← Nat.add_assoc,← Nat.add_assoc]
    exact Nat.add_le_add beforeLe restLe
  simp only [ite_eq_right h,Nat.zero_add]
  exact le keep old

private theorem ordered_weight {rows : List Fixup} (sorted : rows.Pairwise separate)
    {previous xs ys} (le : Ahead previous xs ys)
    (after : ∀ t ∈ previous, ∀ r ∈ rows, separate t r)
    (keep : Fixup → Bool) (closed : ∀ r, keep r → ∀ t, earlier r t → keep t) :
    weight keep (forecast rows xs) ≤ weight keep (forecast rows ys) := by
  induction rows generalizing previous xs ys with
  | nil => exact le keep (fun r _ => closed r)
  | cons r rows ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp sorted
    refine ih tail (advance le r (fun t h => after t h r (by simp))) ?_
    intro t mem u hu
    rcases List.mem_cons.mp mem with rfl | old
    · exact first u hu
    exact after t old u (by simp [hu])

private theorem ordered_pads {rows : List Fixup} (sorted : rows.Pairwise separate)
    {previous xs ys} (le : Ahead previous xs ys)
    (after : ∀ t ∈ previous, ∀ r ∈ rows, separate t r) :
    saving (forecast rows xs) ≤ saving (forecast rows ys) := by
  have all := ordered_weight sorted le after (fun _ => true) (by simp)
  have yes (es : List Edit) : weight (fun _ => true) es = saving es := by
    unfold weight
    rw [List.filter_eq_self.mpr (by intros; rfl)]
  simpa [yes] using all

private theorem at_site {e : Edit} {o : Option Edit} (mem : o ∈ e.alternatives)
    (keep : Fixup → Bool) (acc : List Edit) :
    weight keep (add o acc) ≤ weight keep (e::acc) := by
  have longer (a : Edit) (site : a.site = e.site) (le : e.kept ≤ a.kept) :
      weight keep (a::acc) ≤ weight keep (e::acc) := by
    rw [weight_cons,weight_cons,Edit.saving,Edit.saving,site]
    split
    · exact Nat.add_le_add_right (Nat.sub_le_sub_left le _) _
    exact Nat.le_refl _
  have skip : weight keep acc ≤ weight keep (e::acc) := by
    rw [weight_cons]; exact Nat.le_add_left ..
  unfold Edit.alternatives at mem
  split at mem
  · rename_i chosen
    simp at chosen mem
    rcases mem with rfl|rfl|rfl
    · exact Nat.le_refl _
    · exact longer _ rfl (by rw [chosen.1]; exact (by decide : 2 ≤ 4))
    · exact skip
  split at mem
  · rename_i chosen
    simp at chosen mem
    rcases mem with rfl|rfl|rfl
    · exact Nat.le_refl _
    · exact longer _ rfl (by rw [chosen.1.1]; exact Nat.zero_le _)
    · exact skip
  simp at mem
  rcases mem with rfl|rfl
  · exact Nat.le_refl _
  · exact skip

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
    rw [Nat.add_left_comm]
    exact Nat.add_le_add_left h _

/-- The same monotonicity holds for every prefix of a contribution.
All completions move a fixed site between these two offsets, even
if an earlier ALIGN reservation grows when a call gets shorter. -/
theorem forecast_shift {rows : List Fixup} (order : rows.Pairwise separate)
    {remaining acc es} (plan : Plan Edit.alternatives remaining acc es) (owner x : Nat) :
    shift (forecast rows (remaining ++ acc)) owner x ≤ shift (forecast rows es) owner x ∧
    shift (forecast rows es) owner x ≤ shift (forecast rows acc) owner x := by
  let keep := fun r : Fixup => r.owner == owner && r.offset + r.width ≤ x
  have closed : ∀ r, keep r → ∀ t, earlier r t → keep t := by
    intro r h t k
    simp only [keep,earlier,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at *
    exact ⟨k.1.trans h.1,Nat.le_trans k.2 (Nat.le_trans (Nat.le_add_right ..) h.2)⟩
  have lo : Ahead [] acc es := by
    intro f _
    induction plan with
    | leaf => exact Nat.le_refl _
    | @step o e rows acc result mem _ ih =>
      refine Nat.le_trans ?_ ih
      cases o with
      | none => exact Nat.le_refl _
      | some a => rw [add,weight_cons]; exact Nat.le_add_left ..
  have hi : Ahead [] es (remaining ++ acc) := fun f _ => choices_le plan f
  have lower := ordered_weight order lo (by simp) keep closed
  have upper := ordered_weight order hi (by simp) keep closed
  change x - weight keep (forecast rows (remaining ++ acc)) ≤ x - weight keep (forecast rows es) ∧
    x - weight keep (forecast rows es) ≤ x - weight keep (forecast rows acc)
  exact ⟨Nat.sub_le_sub_left upper x,Nat.sub_le_sub_left lower x⟩

theorem Window.between_fits {w : Window} {base : Nat} {dest : Int} {edits : List Edit}
    (placed : w.early ≤ base ∧ base ≤ w.late) (target : w.first ≤ dest ∧ dest ≤ w.last)
    (even : controlSpan w.site.code % 2 = 0)
    (signed : let delta := dest - (base + shift edits w.owner w.offset : Nat)
              delta % 2 = 0 ∧ -(controlSpan w.site.code : Int) ≤ delta ∧
                delta < (controlSpan w.site.code : Int)) : w.fits edits := by
  unfold Window.fits
  dsimp only
  apply decide_eq_true
  unfold Window.low Window.high
  dsimp only at signed
  omega

private theorem split_saving (w : Window) (es : List Edit) :
    saving es = saving (es.filter (before w.owner w.offset)) + weight w.outside es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have eq : w.outside e.site = !before w.owner w.offset e := rfl
    rw [weight_cons,eq,List.filter_cons]
    have cat (xs : List Edit) : saving (e::xs) = e.saving + saving xs := by simp [saving]
    by_cases test : before w.owner w.offset e <;> simp [test,cat,ih,Nat.add_assoc,Nat.add_left_comm]

private theorem outside_pads (w : Window) (rows : List Fixup) (es : List Edit) :
    weight w.outside (forecast rows es) ≤ weight w.outside es +
      ((rows.filter w.outside).map Fixup.width).sum := by
  induction rows generalizing es with
  | nil => simp [forecast]
  | cons r rows ih =>
    have h := ih (padEdit es r::es)
    rw [weight_cons,show (padEdit es r).site = r from rfl] at h
    have saved : (padEdit es r).saving ≤ r.width := Nat.sub_le _ _
    change weight w.outside (forecast rows (padEdit es r::es)) ≤ _
    by_cases keep : w.outside r <;> simp [keep] at h ⊢ <;> omega

private theorem saved_cons (w : Window) (e : Edit) (es : List Edit) :
    w.saved (e::es) = (if w.outside e.site then 0 else e.saving) + w.saved es := by
  have eq : w.outside e.site = !before w.owner w.offset e := rfl
  by_cases h : before w.owner w.offset e <;> simp [Window.saved,saving,eq,h]

private theorem saved_plan {remaining acc es} (plan : Plan Edit.alternatives remaining acc es)
    {w : Window} (ok : remaining.all w.byWord) : w.saved es % 4 = w.saved acc % 4 := by
  induction plan with
  | leaf => rfl
  | @step o e rows acc result mem _ ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨allowed,tail⟩ := ok
    rw [ih tail]
    cases o with
    | none => rfl
    | some a =>
      unfold Window.byWord at allowed
      have h := List.all_eq_true.mp allowed _ mem
      simp only [Option.all_some,Bool.or_eq_true,beq_iff_eq] at h
      rw [add,saved_cons]
      split
      · rw [Nat.zero_add]
      · rename_i inside
        rw [Nat.add_mod,h.resolve_left inside,Nat.zero_add,Nat.mod_mod]

private theorem saved_pads (w : Window) (rows : List Fixup) (es : List Edit)
    (ok : rows.all w.outside) : w.saved (forecast rows es) = w.saved es := by
  induction rows generalizing es with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨outside,tail⟩ := ok
    change w.saved (forecast rs (padEdit es r::es)) = _
    rw [ih _ tail,saved_cons,show (padEdit es r).site = r from rfl,ite_eq_left outside,Nat.zero_add]

theorem Window.cap_bound {w : Window} {remaining acc es} {rows : List Fixup}
    (plan : Plan Edit.alternatives remaining acc es) (positive : ¬ w.low ≤ 0)
    (legal : w.fits (forecast rows es)) : w.saved (forecast rows es) ≤ w.cap rows remaining acc := by
  have h := (of_decide_eq_true legal).1
  change w.low ≤ ↑(w.offset - w.saved (forecast rows es)) at h
  have budget : w.saved (forecast rows es) ≤ w.offset - w.low.toNat := by omega
  unfold cap
  dsimp only
  split
  · rename_i onlyWords
    obtain ⟨pads,steps⟩ := Bool.and_eq_true_iff.mp onlyWords
    have modulus := saved_plan plan steps
    rw [saved_pads w rows es pads] at budget ⊢
    clear h positive
    omega
  · exact budget

theorem Window.limit_bound {remaining acc es} (plan : Plan Edit.alternatives remaining acc es)
    {ws : List Window} {rows : List Fixup} (fits : ws.all (·.fits (forecast rows es)))
    {upper : Nat} (bound : saving (forecast rows es) ≤ upper) :
    saving (forecast rows es) ≤ limit ws rows remaining acc upper := by
  induction ws generalizing upper with
  | nil => exact bound
  | cons w ws ih =>
    simp only [List.all_cons,Bool.and_eq_true] at fits
    obtain ⟨legal,tail⟩ := fits
    rw [limit,List.foldl_cons]
    apply ih tail
    split
    · exact bound
    rename_i positive
    have cap := Window.cap_bound plan positive legal
    unfold Window.saved at cap
    have extra := outside_pads w rows es
    have suffix := choices_le plan w.outside
    have split := split_saving w (forecast rows es)
    change saving (forecast rows es) ≤ min upper (w.cap rows remaining acc +
      weight w.outside (remaining ++ acc) + ((rows.filter w.outside).map Fixup.width).sum)
    refine Nat.le_min.mpr ⟨bound,?_⟩
    rw [split,Nat.add_assoc]
    exact Nat.add_le_add cap (Nat.le_trans extra (Nat.add_le_add_right suffix _))

theorem forecast_saves (rows : List Fixup) (es : List Edit) :
    saving es ≤ saving (forecast rows es) := by
  induction rows generalizing es with
  | nil => exact Nat.le_refl _
  | cons r rs ih =>
    exact Nat.le_trans (by simp [saving]) (ih (padEdit es r::es))

theorem forecast_bound {rows : List Fixup} (order : rows.Pairwise separate)
    {remaining acc es} (plan : Plan Edit.alternatives remaining acc es) :
    saving (forecast rows es) ≤ saving (forecast rows (remaining ++ acc)) ∧
    saving es ≤ saving (remaining ++ acc) := by
  have le : Ahead [] es (remaining ++ acc) := fun keep _ => choices_le plan keep
  exact ⟨ordered_pads order le (by simp),ordered_pads (rows := []) (by simp) le (by simp)⟩

theorem Window.possible_of_fits {rows : List Fixup} (order : rows.Pairwise separate)
    {remaining acc es} (plan : Plan Edit.alternatives remaining acc es) {ws : List Window}
    (fits : ws.all (·.fits (forecast rows es))) : possible ws rows remaining acc := by
  unfold possible
  split
  · rfl
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply List.all_eq_true.mpr
    intro w mem
    obtain ⟨lo,hi⟩ := forecast_shift order plan w.owner w.offset
    have inRange := List.all_eq_true.mp fits w mem
    simp only [Window.fits,decide_eq_true_eq] at inRange ⊢
    exact ⟨Int.le_trans inRange.1 (Int.ofNat_le.mpr hi),Int.le_trans (Int.ofNat_le.mpr lo) inRange.2⟩
  split
  · have bound := Window.limit_bound plan fits (forecast_bound order plan).1
    apply List.all_eq_true.mpr
    intro w mem
    have loc := (of_decide_eq_true (List.all_eq_true.mp fits w mem)).2
    unfold shift at loc
    have bytes := split_saving w (forecast rows es)
    apply decide_eq_true
    omega
  · rfl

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
