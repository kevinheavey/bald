import OrderedNames

/-! Recover the domain of the translated name index from order.settle.
Settled alone gives preservation in the other direction. -/
open Aeneas Aeneas.Std Result
namespace bald_undefined_diagnose.DriverProductionEligibility
open bald_resolve_assign
open bald_resolve_assign.bald_resolve_types (Global)
open bald_resolve_assign.bald_resolve_names (NameIndex)
open NameBytes (bytes)

variable {α : Type} [bald_resolve_assign.Foreign α] [bald_resolve_assign.Calls α]
  {look : NameIndex (σ := α) → List Nat → Option Nat}
  {spell : bald_resolve_assign.bald_global_name.ShortBytes (σ := α) → List Nat}
  {keys : bald_resolve_assign.bald_input_name.NameHashKeys (σ := α)}
  {O : Type} {inst : order.Others (σ := α) O}

private theorem unbind {A B : Type} {m : Result A} {f : A → Result B} {out : B}
    (h : (m >>= f) = ok out) : ∃ x, m = ok x ∧ f x = ok out := by
  cases m <;> simp_all

private theorem equal {A : Type} {x y : A} (h : ok x = ok y) : x = y := by simpa using h

set_option maxRecDepth 8192 in
private theorem bounds (finds : Finds look spell keys) (idle : Idle inst)
    {shards sh1 : NameIndex (σ := α)} {gs gs1 : alloc.vec.Vec (Global (σ := α))}
    {wanted s ids s1} (few : gs.val.length + 3 < 2^32)
    (tabled : Tabled look spell shards gs.val)
    (ran : order.take_bounds inst shards gs keys wanted s = ok (ids,sh1,gs1,s1)) :
    Next look spell shards gs.val
      (if wanted then ["_edata","__bss_start","_end"].map LinkReserved.ascii else []) sh1 gs1.val := by
  unfold order.take_bounds at ran
  cases wanted with
  | false =>
    simp only [Bool.false_eq_true,ite_false] at ran
    cases equal ran
    exact Next.start tabled
  | true =>
    simp only [ite_true] at ran ⊢
    obtain ⟨⟨gs2,sh2,ids2⟩,first,ran⟩ := unbind ran
    simp only [uncurry] at ran
    obtain ⟨⟨sh3,gs3,s3,ids3⟩,other,ran⟩ := unbind ran
    simp only [uncurry] at ran
    cases equal ran
    obtain ⟨e1,e2,_⟩ := idle.target other
    simp only at e1 e2
    subst e1 e2
    have spelled : [bytes DATA_END,bytes BSS_START,bytes IMAGE_END] =
        ["_edata","__bss_start","_end"].map LinkReserved.ascii := by
      simp only [DATA_END,BSS_START,IMAGE_END]; decide
    rw [← spelled]
    exact (bounds_exact finds few tabled (by simp only [DATA_END,BSS_START,IMAGE_END]; decide) first).1

set_option maxHeartbeats 1000000 in
/-- The binding and alias callbacks preserve the index under the ordinary
contracts. Thus a lookup outside the three ways of adding names already
had a row before settlement. No assumption on strong-reference writes. -/
theorem previous (finds : Finds look spell keys) (idle : Idle inst) {may must}
    (binds : Binds inst spell may must) {plan : order.Plan} {arena shards values s r}
    {gs : alloc.vec.Vec (Global (σ := α))}
    (few : gs.val.length + 3 + plan.numbers.val.length + plan.forced.val.length < 2^32)
    (tabled : Tabled look spell shards gs.val)
    (ran : order.settle inst arena shards gs values keys plan s = ok r)
    {n i} (hit : look r.2.1 n = some i) (free : plan.bounds = true → ¬ Three n)
    (noValue : latest (rows plan.numbers.val) n = none)
    (unforced : n ∉ plan.forced.val.map written) :
    ∃ a, At look shards gs.val n = some a := by
  unfold order.settle at ran
  obtain ⟨⟨ids,sh1,gs1,s1⟩,take,ran⟩ := unbind ran
  simp only [uncurry] at ran
  obtain ⟨⟨a2,sh2,gs2,s2,v2⟩,before,ran⟩ := unbind ran
  simp only [uncurry] at ran
  obtain ⟨⟨a3,gs3,sh3,v3⟩,numbers_,ran⟩ := unbind ran
  simp only [uncurry] at ran
  obtain ⟨⟨a4,sh4,gs4,s4,v4⟩,between,ran⟩ := unbind ran
  simp only [uncurry] at ran
  obtain ⟨⟨a5,gs5,sh5⟩,forced_,ran⟩ := unbind ran
  simp only [uncurry] at ran
  obtain ⟨⟨a6,sh6,gs6,s6,v6⟩,behind,ran⟩ := unbind ran
  simp only [uncurry] at ran
  obtain ⟨⟨sh7,gs7,s7,v7⟩,bind_,ran⟩ := unbind ran
  simp only [uncurry] at ran
  obtain ⟨⟨sh8,gs8,s8,v8⟩,alias_,ran⟩ := unbind ran
  simp only [uncurry,alloc.vec.Vec.deref_mut,lift,bind_ok] at ran
  obtain ⟨_,_,ran⟩ := unbind ran
  rw [← equal ran] at hit
  obtain ⟨e,f⟩ := idle.numbers before; simp only at e f; subst e f
  obtain ⟨e,f⟩ := idle.forced between; simp only at e f; subst e f
  obtain ⟨e,f⟩ := idle.after behind; simp only at e f; subst e f
  obtain ⟨e,f⟩ := idle.aliases alias_; simp only at e f; subst e f
  have first := bounds finds idle (by omega) tabled take
  have size1 := first.size
  have small : gs2.val.length ≤ gs.val.length + 3 := by
    split at size1 <;> simp at size1 <;> omega
  have second := numbers_exact finds (by omega) first.tabled numbers_
  have size2 := second.size
  have rowed : (rows plan.numbers.val).length ≤ plan.numbers.val.length := by
    unfold rows; exact (List.length_filter_le _ _).trans (by simp)
  have third := names_exact finds (by omega) second.tabled forced_
  dsimp only at hit
  have same := (binds bind_).1
  dsimp only at same
  rw [same] at hit
  obtain ⟨a,here,_⟩ := (third.tabled n i).mp hit
  have old : n ∉ (if plan.bounds then ["_edata","__bss_start","_end"].map LinkReserved.ascii else []) := by
    split
    · exact free (by assumption)
    · simp
  refine ⟨a,?_⟩
  rw [← first.others n old,← second.others n noValue,← third.others n unforced,At,hit]
  exact here

#print axioms previous
end bald_undefined_diagnose.DriverProductionEligibility
