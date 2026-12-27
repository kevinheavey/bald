import Batteries.Tactic.OpenPrivate
import DriverRefusalWeakOrder

/-! Follow GNU settlement with the Rest cursor reset after take_bounds.
Track visibility and lost_copy across the final image definitions. -/
open Aeneas Aeneas.Std Result bald_resolve_assign
namespace LinkReference.Equivalence.DriverRefusalWork
open DriverRefusalWeak
open bald_resolve_types (Global)
open bald_resolve_names (NameIndex)
open private unbind equal taken define_loop number at_split at_join from OrderedNames
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
variable {σ O : Type} [Foreign σ]
  {look : NameIndex (σ := σ) → List Nat → Option Nat}
  {spell : bald_global_name.ShortBytes (σ := σ) → List Nat}
  {inst : order.Others (σ := σ) O}


/-- Foreign Others state projections for bald-resolve-run/src/steps.rs.
Bind appends its input range. Other hooks preserve the ID list. -/
structure Cursor (inst : order.Others (σ := σ) O) where
  first : O → Nat
  ids : O → List Nat
  target : ∀ {s sh gs xs r}, inst.target_bounds s sh gs xs = ok r → ids r.2.2.1 = ids s
  reset : ∀ {s a sh gs v r}, inst.before_numbers s a sh gs v = ok r →
    first r.2.2.2.1 = gs.val.length ∧ ids r.2.2.2.1 = ids s
  before : ∀ {s a sh gs v r}, inst.before_forced s a sh gs v = ok r →
    first r.2.2.2.1 = first s ∧ ids r.2.2.2.1 = ids s
  after : ∀ {s a sh gs v r}, inst.after_forced s a sh gs v = ok r →
    first r.2.2.2.1 = first s ∧ ids r.2.2.2.1 = ids s
  bind : ∀ {s sh gs v r}, inst.bind s sh gs v = ok r →
    ids r.2.2.1 = ids s ++ List.range' (first s) (gs.val.length - first s)
  aliases : ∀ {s sh gs v xs r}, inst.alias s sh gs v xs = ok r → ids r.2.2.1 = ids s

def PlainBind (inst : order.Others (σ := σ) O)
    (spell : bald_global_name.ShortBytes (σ := σ) → List Nat) : Prop :=
  ∀ {s sh gs v r}, inst.bind s sh gs v = ok r →
    ∀ (i : Nat) g h, gs.val[i]? = some g → r.2.1.val[i]? = some h →
      Short (spell g.name) → g.visibility = 0#u8 → g.lost_copy = .None →
      h.visibility = 0#u8 ∧ h.lost_copy = .None

/-- Restrict the callback to the ID vector reached in this run.
The actual settlement below proves this guard succeeds. This localizes
universal bind lemmas without requiring uniqueness on unreachable states. -/
def Cursor.atIds (c : Cursor inst) (xs : List Nat) : order.Others (σ := σ) O :=
  { inst with bind := fun s sh gs v => do
      let r ← inst.bind s sh gs v
      if c.ids r.2.2.1 = xs then ok r else fail .panic }

theorem Cursor.idle (c : Cursor inst) (xs) (h : Idle inst) : Idle (c.atIds xs) :=
  ⟨h.target,h.numbers,h.forced,h.after,h.aliases⟩

theorem Cursor.called (c : Cursor inst) {xs s sh gs v r}
    (h : (c.atIds xs).bind s sh gs v = ok r) :
    inst.bind s sh gs v = ok r ∧ c.ids r.2.2.1 = xs := by
  obtain ⟨a,ran,e⟩ := unbind h
  split at e
  · cases equal e; exact ⟨ran,by assumption⟩
  · simp at e

variable [Calls σ] {keys : bald_input_name.NameHashKeys (σ := σ)}

private theorem takenIds (c : Cursor inst) {sh gs wanted s ids sh1 gs1 s1}
    (run : order.take_bounds inst sh gs keys wanted s = ok (ids,sh1,gs1,s1)) :
    c.ids s1 = c.ids s := by
  unfold order.take_bounds at run
  cases wanted
  · simp only [Bool.false_eq_true,ite_false] at run
    cases equal run; rfl
  · simp only [ite_true] at run
    obtain ⟨⟨_,_,_⟩,_,run⟩ := unbind run
    simp only [uncurry] at run
    obtain ⟨⟨_,_,_,_⟩,other,run⟩ := unbind run
    simp only [uncurry] at run
    cases equal run
    exact c.target other

theorem settle (c : Cursor inst) (finds : Finds look spell keys) (idle : Idle inst)
    {may must}
    {plan : order.Plan} {arena shards values s r} {gs : alloc.vec.Vec (Global (σ := σ))}
    (binds : Binds (c.atIds (c.ids s)) spell may must)
    (keep : PlainBind (c.atIds (c.ids s)) spell)
    (few : gs.val.length + 3 + plan.numbers.val.length + plan.forced.val.length < 2^32)
    (tabled : Tabled look spell shards gs.val)
    (free : plan.numbers.val = []) (none : plan.forced.val = [])
    (ran : order.settle inst arena shards gs values keys plan s = ok r) :
    c.ids r.2.2.2.2 = c.ids s ∧
    order.settle (c.atIds (c.ids s)) arena shards gs values keys plan s = ok r ∧
    ∀ n g, Short n → ¬ Three n → At look shards gs.val n = some g →
      g.visibility = 0#u8 → g.lost_copy = .None →
      ∃ h, At look r.2.1 r.2.2.1.val n = some h ∧ h.visibility = 0#u8 ∧ h.lost_copy = .None := by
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
  obtain ⟨gs9,last,ran⟩ := unbind ran
  rw [← equal ran]
  obtain ⟨e,f⟩ := idle.numbers before; simp only at e f; subst e f
  obtain ⟨e,f⟩ := idle.forced between; simp only at e f; subst e f
  obtain ⟨e,f⟩ := idle.after behind; simp only at e f; subst e f
  obtain ⟨e,f⟩ := idle.aliases alias_; simp only at e f; subst e f
  obtain ⟨names,limit,mem,first,ids_⟩ := taken finds idle (by omega) tabled take
  have size1 := first.size
  have second := numbers_exact finds (by omega) first.tabled numbers_
  have size2 := second.size
  have rowed : (rows plan.numbers.val).length ≤ plan.numbers.val.length := by
    unfold rows; exact (List.length_filter_le _ _).trans (by simp)
  have third := names_exact finds (by omega) second.tabled forced_
  have sameIds : c.ids s7 = c.ids s := by
    obtain ⟨reset,old⟩ := c.reset before
    obtain ⟨pre,preIds⟩ := c.before between
    obtain ⟨post,postIds⟩ := c.after behind
    have append := c.bind bind_
    simp only at reset old pre preIds post postIds append
    have size3 := third.size
    rw [none,List.map_nil,List.length_nil] at size3
    rw [free] at size2
    change gs4.val.length ≤ gs2.val.length + 0 at size2
    rw [append,post,pre,reset,postIds,preIds,old,takenIds c take,
      Nat.sub_eq_zero_of_le (by omega)]
    simp
  have call : (c.atIds (c.ids s)).bind s6 sh6 gs6 v6 = ok (sh8,gs8,s7,v7) := by
    simp [Cursor.atIds,bind_,sameIds]
  refine ⟨(c.aliases alias_).trans sameIds,?_,?_⟩
  · unfold order.settle
    have sameTake : order.take_bounds (c.atIds (c.ids s)) shards gs keys plan.bounds s =
        ok (ids,sh2,gs2,s1) := take
    simp only [sameTake,bind_ok,uncurry]
    unfold Cursor.atIds
    simp only [before,bind_ok,uncurry,numbers_,between,forced_,behind,bind_,sameIds,
      ite_true,alias_,alloc.vec.Vec.deref_mut,lift]
    rw [show define_all _ _ = ok gs9 from last,bind_ok]
  obtain ⟨e,size7,left⟩ := binds call
  simp only at e size7 left
  obtain ⟨it,start,last⟩ := unbind last
  cases equal start
  obtain ⟨size9,ends⟩ := define_loop (alloc.vec.Vec.deref ids) ids.val 0 _ _ (by simp [alloc.vec.Vec.deref]) last
  rw [e]
  simp only
  intro n g short other initial vis clean
  have absent : n ∉ names := fun h => other ((mem _).mp h).2
  have beforeG : At look sh6 gs6.val n = some g := by
    rw [third.others n (by simp [none]),second.others n (by rw [free];rfl),first.others n absent]
    exact initial
  obtain ⟨i,l,here⟩ := at_split beforeG
  obtain ⟨g7,h7,_⟩ := left i g here
  have notBound : i ∉ ids.val.map number := by
    intro m
    have : some i ∈ names.map (look sh2) := by
      rw [← ids_]; obtain ⟨id,here',rfl⟩ := List.mem_map.mp m; exact List.mem_map.mpr ⟨id,here',rfl⟩
    obtain ⟨m,mem_,l1⟩ := List.mem_map.mp this
    obtain ⟨x,xat,xn⟩ := (third.tabled m i).mp (third.numbers _ _ (second.numbers _ _ l1))
    obtain ⟨y,yat,yn⟩ := (third.tabled n i).mp l
    rw [xat] at yat; cases yat
    rw [← yn,xn] at absent
    exact absent mem_
  have final := ends i g7 h7
  rw [ite_eq_right notBound] at final
  obtain ⟨g0,slot,nm⟩ := (third.tabled _ _).mp l
  cases Option.some.inj (slot.symm.trans here)
  exact ⟨g7,at_join l final,keep call i _ _ here h7 (nm.symm ▸ short) vis clean⟩

#print axioms settle
end LinkReference.Equivalence.DriverRefusalWork
