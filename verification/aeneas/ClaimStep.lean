import ServeStep

/-! Which archive member provides each name, on the Rust that ships. `Chosen` keeps a map from the
names of several archives to the member that was loaded for them. `admits` and `claim_multi_names`
change it as the model of the drain says: a name keeps its first provider, except where LLD would load both. -/
open Aeneas Aeneas.Std Result bald_resolve_extract_pipeline
open bald_resolve_extract_pipeline.bald_resolve_extract_chosen (Chosen Claim)
namespace ClaimStep
open AppendRows
open SeedNeeds (Table Entry)
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The provider that the map has for a name, and how it was chosen. -/
def got (c : Chosen (σ := σ)) (k : Std.Usize) : Option (Std.Usize × Claim) :=
  (c.providers.entries.find? fun e => decide (k = e.1)).map Prod.snd

private theorem same (q x : Std.Usize) : core.cmp.EqUsize.partialEqInst.eq q x = ok (decide (q = x)) := by
  rfl

private theorem claim_eq {a b : Claim} {r : Bool} (h : Claim.Insts.CoreCmpPartialEqClaim.eq a b = ok r) : r = true ↔ a = b := by
  unfold Claim.Insts.CoreCmpPartialEqClaim.eq at h
  have h := ok_inj h
  subst h
  cases a <;> cases b <;> simp [Discriminant.read_discriminant,Claim.read_discriminant]

omit [Calls σ] in
/-- What claiming one name does. -/
theorem claim_exact {c c' : Chosen (σ := σ)} {order} {i k : Std.Usize} {claim : Claim} (run : Chosen.claim_name c order i claim k = ok c') :
    (∀ n, got c' n = if n = k then some ((got c k).getD (i,claim)) else got c n) ∧
      ((∀ j, got c k = some (j,.Picked) → j = i ∨ order.backward j i = ok true) ∧ c'.contested = c.contested ∨ c'.contested.1 = true) := by
  unfold Chosen.claim_name at run
  obtain ⟨e,put,entered,value,wrote⟩ := std.collections.hash.map.HashMap.entry_or_insert.spec core.cmp.EqUsize c.providers k (i,claim) (same k)
  replace run := bound run
  obtain ⟨⟨e',back⟩,h,run⟩ := run
  cases ok_inj (entered.symm.trans h)
  clear h
  replace run := bound run
  obtain ⟨⟨⟨j,cl⟩,put'⟩,h,run⟩ := run
  have both := ok_inj (value.symm.trans h)
  clear h value entered
  have there : (got c k).getD (i,claim) = (j,cl) := congrArg Prod.fst both
  cases congrArg Prod.snd both
  clear both
  replace run := bound run
  obtain ⟨b,eqs,run⟩ := run
  have names (x : Chosen (σ := σ)) (h : x.providers = ⟨(put (j,cl)).entries⟩) n : got x n = if n = k then some ((got c k).getD (i,claim)) else got c n := by
    rw [there]
    unfold got
    rw [h]
    exact wrote (j,cl) n
  have picked : b = true ↔ cl = .Picked := claim_eq eqs
  have mine : ∀ {j'}, got c k = some (j',.Picked) → j' = j ∧ cl = .Picked := by
    intro j' g
    rw [g] at there
    cases there
    exact ⟨rfl,rfl⟩
  cases b with
  | false =>
    simp only [Bool.false_eq_true,ite_false] at run
    cases ok_inj run
    exact ⟨names _ rfl,.inl ⟨fun j' g => absurd (picked.2 (mine g).2) (by decide),rfl⟩⟩
  | true =>
    simp only [ite_true] at run
    split at run
    · replace run := bound run
      obtain ⟨b1,back1,run⟩ := run
      cases b1 with
      | true =>
        cases ok_inj run
        exact ⟨names _ rfl,.inl ⟨fun j' g => .inr ((mine g).1 ▸ back1),rfl⟩⟩
      | false =>
        simp only [Bool.false_eq_true,ite_false] at run
        replace run := bound run
        obtain ⟨⟨_,set⟩,hs,run⟩ := run
        cases ok_inj hs
        cases ok_inj run
        exact ⟨names _ rfl,.inr rfl⟩
    · rename_i eq
      cases ok_inj run
      exact ⟨names _ rfl,.inl ⟨fun j' g => .inl (by rw [(mine g).1]; exact (UScalar.eq_equiv _ _).2 (by simpa using eq)),rfl⟩⟩

omit [Calls σ] in
/-- Claiming a name does not touch the names that a group defines later. -/
theorem claim_shadows {c c' : Chosen (σ := σ)} {order} {i k : Std.Usize} {claim : Claim} (run : Chosen.claim_name c order i claim k = ok c') :
    c'.group_shadows = c.group_shadows := by
  unfold Chosen.claim_name at run
  repeat' first
    | (cases ok_inj run; rfl)
    | (replace run := bound run; obtain ⟨_,_,run⟩ := run)
    | split at run

/-- `note_redefined` changes no provider. It may report through an atomic, which the translation does not show. -/
theorem redefined_same {c c' : Chosen (σ := σ)} {order} {i : Std.Usize} (run : Chosen.note_redefined c order i = ok c') :
    c'.providers = c.providers ∧ c'.contested = c.contested ∧ c'.group_shadows = c.group_shadows := by
  unfold Chosen.note_redefined at run
  obtain ⟨b,_,run⟩ := bound run
  cases b with
  | true =>
    simp only [ite_true] at run
    obtain ⟨_,_,run⟩ := bound run
    cases ok_inj run
    exact ⟨rfl,rfl,rfl⟩
  | false =>
    simp only [Bool.false_eq_true,ite_false] at run
    obtain ⟨b1,_,run⟩ := bound run
    cases b1 with
    | true => cases ok_inj run; exact ⟨rfl,rfl,rfl⟩
    | false =>
      simp only [Bool.false_eq_true,ite_false] at run
      obtain ⟨v,_,run⟩ := bound run
      cases ok_inj run
      exact ⟨rfl,rfl,rfl⟩

/-- What `admits` answers and records, for a plain reference. A name of one archive is not in the map. -/
theorem admits_exact {c c' : Chosen (σ := σ)} {t : Table} {q : Entry} {i : Std.Usize} {b : Bool} (plain : q.upgrade_common = false)
    (run : Chosen.admits c t q i = ok (b,c')) : ∃ multi, q.entry.multi = ok multi ∧
      if multi then ∃ k, q.entry.key = ok k ∧ ∃ j cl, (got c k).getD (i,.Picked) = (j,cl) ∧
        if j = i then b = true ∧ c'.contested = c.contested ∧ ∀ n, got c' n = if n = k then some (j,cl) else got c n
        else ∃ back, t.order.backward j i = ok back ∧ c'.contested.1 = (c.contested.1 || !back) ∧
          (b = true → cl = .Lld ∧ Chosen.scan_pick t q i = ok false) ∧
          ∀ n, got c' n = if n = k then some (if b then (i,.Picked) else (j,cl)) else got c n
      else b = true ∧ c'.contested = c.contested ∧ ∀ n, got c' n = got c n := by
  obtain ⟨entry,member,fallback,upgrade,later,group,here,early,blocked,expression,late⟩ := q
  cases plain
  unfold Chosen.admits at run
  replace run := bound run
  obtain ⟨order,ho,run⟩ := run
  cases ok_inj (show ok t.order = ok order from ho)
  clear ho
  replace run := bound run
  obtain ⟨dup,_,run⟩ := run
  replace run := bound run
  obtain ⟨fields,first,run⟩ := run
  have start : ∃ x : Chosen (σ := σ), fields = (x.shared_commons,x.reasons,x.causal_only,x.triggers,x.read_at,x.library_passes,x.drawing,x.followed,x.released_late,x.missed_late,x.released_needed,x.load_at,x.restart_on_conflict,x.map_walk,x.group_passes,x.weak_definers,x.weak_pairs,x.weak_order,x.providers,x.contested,x.order,x.lld_frontiers,x.lld_omit_member_causes,x.lld_picks,x.lld_conflict,x.last_lld_load,x.lld_shadowed,x.walked,x.drains,x.seeds,x.redefined,x.unproved,x.sweeps,x.group_shadows,x.visit,x.strong_definers) ∧
      x.providers = c.providers ∧ x.contested = c.contested := by
    clear run
    cases dup with
    | false =>
      simp only [Bool.false_eq_true,ite_false] at first
      exact ⟨c,(ok_inj first).symm,rfl,rfl⟩
    | true =>
      simp only [ite_true,Bool.false_eq_true,ite_false] at first
      replace first := bound first
      obtain ⟨d,_,first⟩ := first
      replace first := bound first
      obtain ⟨b7,_,first⟩ := first
      cases b7 with
      | false =>
        simp only [Bool.false_eq_true,ite_false] at first
        exact ⟨c,(ok_inj first).symm,rfl,rfl⟩
      | true =>
        simp only [ite_true] at first
        replace first := bound first
        obtain ⟨c1,noted,first⟩ := first
        exact ⟨c1,(ok_inj first).symm,(redefined_same noted).imp_right And.left⟩
  clear first
  obtain ⟨x,rfl,providers,contested⟩ := start
  have old n : got x n = got c n := by unfold got; rw [providers]
  dsimp only at run
  simp only [Bool.false_eq_true,ite_false] at run
  replace run := bound run
  obtain ⟨multi,hm,run⟩ := run
  refine ⟨multi,hm,?_⟩
  cases multi with
  | false =>
    simp only [Bool.false_eq_true,ite_false] at run ⊢
    cases ok_inj run
    exact ⟨rfl,contested,old⟩
  | true =>
    simp only [ite_true] at run ⊢
    replace run := bound run
    obtain ⟨k,hk,run⟩ := run
    refine ⟨k,hk,?_⟩
    obtain ⟨e,put,entered,value,wrote⟩ := std.collections.hash.map.HashMap.entry_or_insert.spec core.cmp.EqUsize x.providers k (i,Claim.Picked) (same k)
    replace run := bound run
    obtain ⟨⟨e',back⟩,h,run⟩ := run
    cases ok_inj (entered.symm.trans h)
    clear h
    replace run := bound run
    obtain ⟨⟨⟨j,cl⟩,put'⟩,h,run⟩ := run
    have both := ok_inj (value.symm.trans h)
    clear h value entered
    have there : (got x k).getD (i,.Picked) = (j,cl) := congrArg Prod.fst both
    cases congrArg Prod.snd both
    clear both
    refine ⟨j,cl,old k ▸ there,?_⟩
    have names (y : Chosen (σ := σ)) w (h : y.providers = ⟨(put w).entries⟩) n : got y n = if n = k then some w else got c n := by
      rw [← old]
      unfold got
      rw [h]
      exact wrote w n
    change (if j = i then _ else _) = _ at run
    split at run
    · rename_i eq
      cases ok_inj run
      rw [ite_eq_left eq]
      exact ⟨rfl,contested,names _ _ rfl⟩
    · rename_i eq
      rw [ite_eq_right eq]
      replace run := bound run
      obtain ⟨lld,eqs,run⟩ := run
      have chosen : lld = true ↔ cl = .Lld := claim_eq eqs
      replace run := bound run
      obtain ⟨both,hb,run⟩ := run
      replace run := bound run
      obtain ⟨b9,backs,run⟩ := run
      replace run := bound run
      obtain ⟨⟨b10,set⟩,hs,run⟩ := run
      cases ok_inj hs
      refine ⟨b9,backs,?_⟩
      have why : both = true → cl = .Lld ∧ Chosen.scan_pick t ⟨entry,member,fallback,false,later,group,here,early,blocked,expression,late⟩ i = ok false := by
        intro h
        subst h
        cases lld with
        | false => simp at hb
        | true =>
          simp only [ite_true] at hb
          replace hb := bound hb
          obtain ⟨s,hs,hb⟩ := hb
          refine ⟨chosen.1 rfl,?_⟩
          cases s with
          | false => exact hs
          | true => simp at hb
      cases both with
      | true =>
        simp only [ite_true] at run
        cases ok_inj run
        refine ⟨?_,why,names _ _ rfl⟩
        rw [← contested]; cases x.contested.1 <;> cases b9 <;> rfl
      | false =>
        simp only [Bool.false_eq_true,ite_false] at run
        cases ok_inj run
        refine ⟨?_,why,names _ _ rfl⟩
        rw [← contested]; cases x.contested.1 <;> cases b9 <;> rfl
#print axioms admits_exact
#print axioms claim_exact
end ClaimStep
