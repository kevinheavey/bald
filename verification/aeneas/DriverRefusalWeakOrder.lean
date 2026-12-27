import Batteries.Tactic.OpenPrivate
import BindFinish

/-! Preserve the actual File encoding through assignment. The weaker
nonzero invariant of OrderedNames also admits command-line references. -/
open Aeneas Aeneas.Std Result bald_resolve_assign
namespace LinkReference.Equivalence.DriverRefusalWeak
open bald_resolve_types (Global)
open bald_resolve_names (NameIndex)
open private unbind equal taken define_loop number at_split at_join from OrderedNames
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
variable {σ O : Type} [Foreign σ]
  {look : NameIndex (σ := σ) → List Nat → Option Nat}
  {spell : bald_global_name.ShortBytes (σ := σ) → List Nat}
  {inst : order.Others (σ := σ) O}

def Short (n : List Nat) : Prop :=
  ¬ bald_resolve_bind_undefined.Reserved n ∧ n.length = 1

def Retains (inst : order.Others (σ := σ) O)
    (spell : bald_global_name.ShortBytes (σ := σ) → List Nat) : Prop :=
  ∀ {s sh gs v r}, inst.bind s sh gs v = ok r →
    ∀ (i : Nat) g h, gs.val[i]? = some g → r.2.1.val[i]? = some h →
      Short (spell g.name) → h.def = g.def ∧ h.strong = g.strong

variable [Calls σ] {keys : bald_input_name.NameHashKeys (σ := σ)}

theorem retain (finds : Finds look spell keys) (idle : Idle inst)
    {may must} (binds : Binds inst spell may must) (keep : Retains inst spell)
    {plan : order.Plan} {arena shards values s r} {gs : alloc.vec.Vec (Global (σ := σ))}
    (few : gs.val.length + 3 + plan.numbers.val.length + plan.forced.val.length < 2^32)
    (tabled : Tabled look spell shards gs.val)
    (ran : order.settle inst arena shards gs values keys plan s = ok r) :
    r.2.2.1.val.length < 2^32 ∧
    ∀ n g, Short n → ¬ Three n → latest (rows plan.numbers.val) n = none →
    n ∉ plan.forced.val.map written → At look shards gs.val n = some g →
    ∃ h, At look r.2.1 r.2.2.1.val n = some h ∧ h.def = g.def ∧ h.strong = g.strong := by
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
  obtain ⟨e,size7,left⟩ := binds bind_
  simp only at e size7 left
  obtain ⟨it,start,last⟩ := unbind last
  cases equal start
  obtain ⟨size9,ends⟩ := define_loop (alloc.vec.Vec.deref ids) ids.val 0 _ _ (by simp [alloc.vec.Vec.deref]) last
  rw [e]
  simp only
  have steady : ∀ m i, look sh2 m = some i → look sh6 m = some i := fun m i h => third.numbers _ _ (second.numbers _ _ h)
  have listed : ∀ n i, look sh6 n = some i → (i ∈ ids.val.map number ↔ n ∈ names) := by
    intro n i l
    constructor
    · intro m
      have : some i ∈ names.map (look sh2) := by
        rw [← ids_]; obtain ⟨id,here,rfl⟩ := List.mem_map.mp m; exact List.mem_map.mpr ⟨id,here,rfl⟩
      obtain ⟨m,mem_,l1⟩ := List.mem_map.mp this
      obtain ⟨x,xat,xn⟩ := (third.tabled m i).mp (steady _ _ l1)
      obtain ⟨y,yat,yn⟩ := (third.tabled n i).mp l
      rw [xat] at yat; cases yat
      rw [← yn,xn]; exact mem_
    · intro mem_
      have : look sh2 n ∈ ids.val.map (fun id => some (number id)) := by rw [ids_]; exact List.mem_map.mpr ⟨n,mem_,rfl⟩
      obtain ⟨id,idm,eq⟩ := List.mem_map.mp this
      have := steady n _ eq.symm
      rw [l] at this; cases this
      exact List.mem_map.mpr ⟨id,idm,rfl⟩

  constructor
  · have size3 := third.size
    rw [List.length_map] at size3
    change gs9.val.length < 2^32
    rw [size9]
    change gs8.val.length < 2^32
    rw [size7]
    omega
  intro n g short free value unforced initial
  have absent : n ∉ names := fun h => free ((mem _).mp h).2
  have before : At look sh6 gs6.val n = some g := by
    rw [third.others n unforced,second.others n value,first.others n absent]
    exact initial
  obtain ⟨i,l,here⟩ := at_split before
  obtain ⟨g7,h7,_⟩ := left i g here
  have := ends i g7 h7
  simp only [listed n i l,absent,ite_false] at this
  obtain ⟨g0,slot,nm⟩ := (third.tabled _ _).mp l
  cases Option.some.inj (slot.symm.trans here)
  exact ⟨g7,at_join l this,keep bind_ i _ _ here h7 (nm.symm ▸ short)⟩

#print axioms retain
end LinkReference.Equivalence.DriverRefusalWeak
