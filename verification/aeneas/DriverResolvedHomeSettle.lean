import OrderedNames
import Batteries.Tactic.OpenPrivate

/-! A reverse lookup through the translated finish. The forward numbering
law alone would permit an extra global under a previously absent name. -/
namespace DriverResolvedHome
open Aeneas Aeneas.Std Result bald_resolve_assign
open bald_resolve_assign.bald_resolve_types (Global)
open bald_resolve_assign.bald_resolve_names (NameIndex)
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {σ : Type} [Foreign σ]
  {look : NameIndex (σ := σ) → List Nat → Option Nat}
  {spell : bald_global_name.ShortBytes (σ := σ) → List Nat}

/-- With a table in both states, equality of the global found under a
name also reflects presence. Preserving old indices then pins the index. -/
private theorem reflectIndex {sh sh'} {gs : List (Global (σ := σ))} {gs' n j}
    (after : Tabled look spell sh' gs')
    (old : ∀ m k, look sh m = some k → look sh' m = some k)
    (same : At look sh' gs' n = At look sh gs n) (hit : look sh' n = some j) :
    look sh n = some j := by
  obtain ⟨g,row,_⟩ := (after _ _).mp hit
  unfold At at same
  rw [hit,Option.bind_some,row] at same
  obtain ⟨k,found,_⟩ := Option.bind_eq_some_iff.mp same.symm
  exact found.trans ((old n k found).symm.trans hit)

open private unbind equal taken from OrderedNames in
/-- Outside the three possible introductions (image bounds, assignments
and forced names), every final index already belonged to the walk. This
uses the shard component of the actual result, including after bind and
alias processing. -/
theorem original [Calls σ] {keys : bald_input_name.NameHashKeys (σ := σ)}
    (finds : Finds look spell keys) {O : Type} {inst : order.Others (σ := σ) O}
    (idle : Idle inst) {may must} (binds : Binds inst spell may must)
    {plan : order.Plan} {arena shards values s r} {gs : alloc.vec.Vec (Global (σ := σ))}
    (few : gs.val.length + 3 + plan.numbers.val.length + plan.forced.val.length < 2^32)
    (tabled : Tabled look spell shards gs.val)
    (ran : order.settle inst arena shards gs values keys plan s = ok r)
    {n j} (plain : plan.bounds = true → ¬ Three n)
    (free : latest (rows plan.numbers.val) n = none) (unforced : n ∉ plan.forced.val.map written)
    (hit : look r.2.1 n = some j) : look shards n = some j := by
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
  obtain ⟨names,short,mem,first,_⟩ := taken finds idle (by omega) tabled take
  have size1 := first.size
  have second := numbers_exact finds (by omega) first.tabled numbers_
  have size2 := second.size
  have rowed : (rows plan.numbers.val).length ≤ plan.numbers.val.length := by
    unfold rows; exact (List.length_filter_le _ _).trans (by simp)
  have third := names_exact finds (by omega) second.tabled forced_
  have fixed := (binds bind_).1
  have outside : n ∉ names := fun m => plain ((mem n).mp m).1 ((mem n).mp m).2
  apply reflectIndex first.tabled first.numbers (first.others n outside)
  apply reflectIndex second.tabled second.numbers (second.others n free)
  apply reflectIndex third.tabled third.numbers (third.others n unforced)
  simp only at fixed
  rw [← fixed]
  exact hit

/-- Negative control for the unforced premise. A forced name that was
absent before settlement finishes strictly outside the old index range,
even if another step also introduced it. -/
theorem freshForced [Calls σ] {keys : bald_input_name.NameHashKeys (σ := σ)}
    (finds : Finds look spell keys) {O : Type} {inst : order.Others (σ := σ) O}
    (idle : Idle inst) {may must} (binds : Binds inst spell may must)
    {plan : order.Plan} {arena shards values s r} {gs : alloc.vec.Vec (Global (σ := σ))}
    (few : gs.val.length + 3 + plan.numbers.val.length + plan.forced.val.length < 2^32)
    (tabled : Tabled look spell shards gs.val)
    (ran : order.settle inst arena shards gs values keys plan s = ok r)
    {n} (asked : n ∈ plan.forced.val.map written) (absent : look shards n = none) :
    ∃ j, look r.2.1 n = some j ∧ gs.val.length ≤ j := by
  obtain ⟨done_,forced,_⟩ := settled finds idle binds few tabled ran
  obtain ⟨g,found⟩ := forced n asked
  obtain ⟨j,hit,row⟩ := Option.bind_eq_some_iff.mp found
  refine ⟨j,hit,Nat.le_of_not_lt fun lt => ?_⟩
  have old := (tabled (spell gs.val[j].name) j).mpr ⟨_,List.getElem?_eq_getElem lt,rfl⟩
  obtain ⟨h,there,spelling⟩ := (done_.tabled _ _).mp (done_.numbers _ _ old)
  obtain rfl := Option.some.inj (there.symm.trans row)
  obtain ⟨u,at_,same⟩ := (done_.tabled _ _).mp hit
  obtain rfl := Option.some.inj (at_.symm.trans row)
  rw [← spelling,same,absent] at old
  cases old

#print axioms freshForced
#print axioms original
end DriverResolvedHome
