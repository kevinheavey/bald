import DriverRefusalWeakAll
import DriverRefusalWeakImport

/-! The two extractions expose different Global types. Strengthen
BindFinish.Handled only at the two copies of the encoded reference. -/
open Aeneas Aeneas.Std Result BindFinish
open bald_resolve_bind_undefined (Sure Marked)
namespace LinkReference.Equivalence.DriverRefusalWeak
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
variable {σ τ O S : Type} [bald_resolve_assign.Foreign σ]
  [bald_resolve_bind_undefined.Foreign τ] [bald_resolve_bind_undefined.Calls τ]
  {inst : bald_resolve_assign.order.Others (σ := σ) O}
  {inner : bald_resolve_bind_undefined.bind.Surroundings (σ := τ) S}
  {rules : bald_resolve_bind_undefined.bind.Rules} {marks : List Nat → Prop}
  {spell : bald_resolve_assign.bald_global_name.ShortBytes (σ := σ) → List Nat}

def Delivered {O S : Type} (inst : bald_resolve_assign.order.Others (σ := σ) O) (inner : bald_resolve_bind_undefined.bind.Surroundings (σ := τ) S)
    (rules : bald_resolve_bind_undefined.bind.Rules) (marks : List Nat → Prop) (spell : bald_resolve_assign.bald_global_name.ShortBytes (σ := σ) → List Nat) : Prop :=
  ∀ {s sh gs v r}, inst.bind s sh gs v = ok r → r.1 = sh ∧ ∃ (hs hs' : Slice (Undef.Global (σ := τ)))
    (candidates : Slice bald_resolve_bind_undefined.bald_input_types.GlobalId) (undefined : alloc.vec.Vec Std.Usize) (t t' : S) (out out' : _),
    Listed spell gs.val hs.val ∧ Listed spell r.2.1.val hs'.val ∧ (candidates.val.map fun c => (show Std.U32 from c).val).Nodup ∧
    (∀ (i : Nat) h n, hs.val[i]? = some h → h.rank = 0#u8 → bald_resolve_bind_undefined.bald_resolve_types.Global.impl.name h = ok n →
      Sure rules (NameBytes.bytes n) ∨ marks (NameBytes.bytes n) → h.version_alias = false ∧ i ∈ candidates.val.map fun c => (show Std.U32 from c).val) ∧
    (∀ n, marks (NameBytes.bytes n) → rules.symbols.ld_lld = false ∧ Marked inner t n) ∧
    bald_resolve_bind_undefined.bind.pending hs candidates = ok undefined ∧
    bald_resolve_bind_undefined.bind.bind_all inner rules t hs (alloc.vec.Vec.deref undefined) out = ok (hs',out',t') ∧
    (∀ (i : Nat) (g : Assign.Global (σ := σ)) h, gs.val[i]? = some g → hs.val[i]? = some h → g.strong = h.strong) ∧
    ∀ (i : Nat) (g : Assign.Global (σ := σ)) h, r.2.1.val[i]? = some g → hs'.val[i]? = some h → g.strong = h.strong

theorem handled (d : Delivered inst inner rules marks spell) :
    Handled inst inner rules marks spell := by
  intro s sh gs v r ran
  obtain ⟨e,a,b,c,l,t,u,o,p,x,y,z,w,f,q,k,src,dst⟩ := d ran
  exact ⟨e,a,b,c,l,t,u,o,p,x,y,z,w,f,q,k,
    fun i g h atG atH nz => (src i g h atG atH) ▸ nz,
    fun i g h atG atH nz => (dst i g h atG atH).symm ▸ nz⟩

theorem preserves (static_ : bald_resolve_bind_undefined.Static inner rules)
    (gnu : rules.symbols.ld_lld = false) (weak : rules.symbols.weak_unresolved = false)
    (d : Delivered inst inner rules marks spell) : Retains inst spell := by
  intro s sh gs v r ran i g h atG atH short
  obtain ⟨_,a,b,_,l,_,_,_,_,before,after,once,_,_,pending,all,src,dst⟩ := d ran
  have list := bald_resolve_bind_undefined.pending_exact pending
  have few : ((alloc.vec.Vec.deref l).val.map (·.val)).Nodup := by
    rw [show (alloc.vec.Vec.deref l).val = l.val by simp [alloc.vec.Vec.deref],list]
    exact once.filter _
  have ia : i < a.val.length := by rw [← before.1]; exact (List.getElem?_eq_some_iff.mp atG).1
  have ib : i < b.val.length := by rw [← after.1]; exact (List.getElem?_eq_some_iff.mp atH).1
  have ca := List.getElem?_eq_getElem ia
  have cb := List.getElem?_eq_getElem ib
  obtain ⟨⟨n,named,eq⟩,_,da⟩ := before.2 _ _ _ atG ca
  have db := (after.2 _ _ _ atH cb).def
  rw [src _ _ _ atG ca,dst _ _ _ atH cb]
  suffices b.val[i].def = a.val[i].def ∧ b.val[i].strong = a.val[i].strong from
    ⟨db.once (this.1.symm ▸ da),this.2⟩
  rcases written static_ few all _ _ _ ca cb with same | ⟨_,_,_,_,_,_,step⟩
  · rw [same]; exact ⟨rfl,rfl⟩
  · rw [← eq] at short
    exact bind_keeps static_ gnu weak named short.1 short.2 step

#print axioms preserves
#print axioms handled
end LinkReference.Equivalence.DriverRefusalWeak
