import DriverRefusalWorkSettle
import DriverRefusalWeakBind

/-! An ordinary single-byte name is neither an image symbol nor a section
marker. In this static GNU case the translated bind leaves its whole row
unchanged, including the visibility and lost-copy state. -/
open Aeneas Aeneas.Std Result BindFinish
namespace LinkReference.Equivalence.DriverRefusalWork
open DriverRefusalWeak
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

section
open bald_resolve_bind_undefined
open bald_resolve_types (Global)
open private bound same from UndefinedNames
variable {τ S : Type} [Foreign τ] [Calls τ] {inst : bind.Surroundings (σ := τ) S}
  {rules : bind.Rules} {n : Slice Std.U8} {g h : Global (σ := τ)} {s s' : S} {at_ : Std.Usize}

private theorem unchangedImport (static_ : bald_resolve_bind_undefined.Static inst rules) {index out out'}
    (gnu : rules.symbols.ld_lld = false) (weak : rules.symbols.weak_unresolved = false)
    (named : bald_resolve_types.Global.impl.name g = ok n) (short : Short (NameBytes.bytes n))
    (ran : bind.import inst rules s at_ index g out = ok (h,out',s')) :
    h = g := by
  have stay : bind.relaxes_away rules n = ok false := by
    simp [bind.relaxes_away,bind.waives_undefined,static_.shared,gnu,shortName short.2]
  obtain ⟨_,_,ran⟩ := bound ran
  simp only [static_.shared,static_.relocatable,weak,Bool.false_eq_true,ite_false,
    named,stay,bind_ok] at ran
  split at ran
  · obtain ⟨⟨_,_⟩,provided,ran⟩ := bound ran
    cases static_.alone _ _ _ _ _ provided
    simp only [uncurry] at ran
    repeat' split at ran
    all_goals cases same ran; rfl
  · cases same ran; rfl

theorem unchangedBind (static_ : bald_resolve_bind_undefined.Static inst rules) {index out out'}
    (gnu : rules.symbols.ld_lld = false) (weak : rules.symbols.weak_unresolved = false)
    (named : bald_resolve_types.Global.impl.name g = ok n) (short : Short (NameBytes.bytes n))
    (ran : bind.bind inst rules s at_ index g out = ok (h,out',s')) :
    h = g := by
  obtain ⟨_,start_,ran⟩ := bound ran
  simp only [gnu,Bool.false_eq_true,ite_false] at start_
  cases same start_
  simp only [uncurry] at ran
  change (bald_resolve_types.Global.impl.name g >>= _) = _ at ran
  obtain ⟨_,read,ran⟩ := bound ran
  cases same (named.symm.trans read)
  obtain ⟨⟨b,_⟩,first_,ran⟩ := bound ran
  simp only [uncurry] at ran
  cases b
  case true => exact absurd (image static_.toUsual first_).1 short.1
  simp only [Bool.false_eq_true,ite_false] at ran
  obtain ⟨⟨_,_,_⟩,second,ran⟩ := bound ran
  obtain ⟨_,read,second⟩ := bound second
  cases same (named.symm.trans read)
  obtain ⟨o,target,second⟩ := bound second
  cases o
  case some => exact absurd (marker target) short.1
  cases same second
  simp only [uncurry,Bool.false_eq_true,ite_false] at ran
  obtain ⟨_,again,ran⟩ := bound ran
  cases same (named.symm.trans again)
  obtain ⟨⟨o,_⟩,third,ran⟩ := bound ran
  simp only [uncurry] at ran
  cases o
  case some => exact absurd (spelled third) short.1
  obtain ⟨⟨b,_⟩,fourth,ran⟩ := bound ran
  simp only [uncurry] at ran
  cases b
  case true => exact absurd fourth (bald_resolve_bind_undefined.mapped static_.toUsual)
  simp only [Bool.false_eq_true,ite_false] at ran
  obtain ⟨⟨b,_⟩,fifth,ran⟩ := bound ran
  simp only [uncurry] at ran
  cases b
  case true => exact absurd (sized fifth) short.1
  simp only [Bool.false_eq_true,ite_false] at ran
  exact unchangedImport static_ gnu weak named short ran
end

open bald_resolve_bind_undefined (Sure Marked)
variable {σ τ O S : Type} [bald_resolve_assign.Foreign σ]
  [bald_resolve_bind_undefined.Foreign τ] [bald_resolve_bind_undefined.Calls τ]
  {inst : bald_resolve_assign.order.Others (σ := σ) O}
  {inner : bald_resolve_bind_undefined.bind.Surroundings (σ := τ) S}
  {rules : bald_resolve_bind_undefined.bind.Rules} {marks : List Nat → Prop}
  {spell : bald_resolve_assign.bald_global_name.ShortBytes (σ := σ) → List Nat}

structure MatchFields (g : Assign.Global (σ := σ)) (h : Undef.Global (σ := τ)) : Prop where
  strong : g.strong = h.strong
  visibility : g.visibility = h.visibility
  clean : g.lost_copy = .None ↔ h.lost_copy = .None

/-- Use the same actual pending and bind_all calls for all fields of each
copy. This strengthens the two cross-extraction copies in Delivered. -/
def Binding {O S : Type} (allowed : O → Prop) (test : List Nat → Prop)
    (inst : bald_resolve_assign.order.Others (σ := σ) O) (inner : bald_resolve_bind_undefined.bind.Surroundings (σ := τ) S)
    (rules : bald_resolve_bind_undefined.bind.Rules) (marks : List Nat → Prop) (spell : bald_resolve_assign.bald_global_name.ShortBytes (σ := σ) → List Nat) : Prop :=
  ∀ {s sh gs v r}, inst.bind s sh gs v = ok r → allowed r.2.2.1 → r.1 = sh ∧ ∃ (hs hs' : Slice (Undef.Global (σ := τ)))
    (candidates : Slice bald_resolve_bind_undefined.bald_input_types.GlobalId) (undefined : alloc.vec.Vec Std.Usize) (t t' : S) (out out' : _),
    Listed spell gs.val hs.val ∧ Listed spell r.2.1.val hs'.val ∧ test (candidates.val.map fun c => (show Std.U32 from c).val) ∧
    (∀ (i : Nat) h n, hs.val[i]? = some h → h.rank = 0#u8 → bald_resolve_bind_undefined.bald_resolve_types.Global.impl.name h = ok n →
      Sure rules (NameBytes.bytes n) ∨ marks (NameBytes.bytes n) → h.version_alias = false ∧ i ∈ candidates.val.map fun c => (show Std.U32 from c).val) ∧
    (∀ n, marks (NameBytes.bytes n) → rules.symbols.ld_lld = false ∧ Marked inner t n) ∧
    bald_resolve_bind_undefined.bind.pending hs candidates = ok undefined ∧
    bald_resolve_bind_undefined.bind.bind_all inner rules t hs (alloc.vec.Vec.deref undefined) out = ok (hs',out',t') ∧
    (∀ (i : Nat) (g : Assign.Global (σ := σ)) h, gs.val[i]? = some g → hs.val[i]? = some h → MatchFields g h) ∧
    ∀ (i : Nat) (g : Assign.Global (σ := σ)) h, r.2.1.val[i]? = some g → hs'.val[i]? = some h → MatchFields g h

abbrev Copied {O S : Type} (inst : bald_resolve_assign.order.Others (σ := σ) O)
    (inner : bald_resolve_bind_undefined.bind.Surroundings (σ := τ) S) :=
  Binding (fun _ => True) List.Nodup inst inner

/-- The callback at the reached vector delivers exactly those indices
to pending. No distinctness premise on the bind or diagnostic inputs. -/
def Linked (c : Cursor inst) (xs : List Nat) (inner : bald_resolve_bind_undefined.bind.Surroundings (σ := τ) S)
    (rules : bald_resolve_bind_undefined.bind.Rules) (marks : List Nat → Prop)
    (spell : bald_resolve_assign.bald_global_name.ShortBytes (σ := σ) → List Nat) : Prop :=
  Binding (fun after => c.ids after = xs) (fun l => l = xs) inst inner rules marks spell

theorem Linked.copied {c : Cursor inst} {xs} (h : Linked c xs inner rules marks spell)
    (once : xs.Nodup) : Copied (c.atIds xs) inner rules marks spell := by
  intro s sh gs v r ran _
  obtain ⟨original,projection⟩ := c.called ran
  obtain ⟨e,a,b,u,l,t,y,o,p,i,j,eq,rest⟩ := h original projection
  exact ⟨e,a,b,u,l,t,y,o,p,i,j,by rw [eq]; exact once,rest⟩

theorem Copied.delivered (d : Copied inst inner rules marks spell) :
    Delivered inst inner rules marks spell := by
  intro s sh gs v r ran
  obtain ⟨e,a,b,c,l,t,u,o,p,x,y,z,w,f,q,k,src,dst⟩ := d ran trivial
  exact ⟨e,a,b,c,l,t,u,o,p,x,y,z,w,f,q,k,
    fun i g h atG atH => (src i g h atG atH).strong,
    fun i g h atG atH => (dst i g h atG atH).strong⟩

theorem fields (static_ : bald_resolve_bind_undefined.Static inner rules)
    (gnu : rules.symbols.ld_lld = false) (weak : rules.symbols.weak_unresolved = false)
    (d : Copied inst inner rules marks spell) :
    ∀ {s sh gs v r}, inst.bind s sh gs v = ok r →
      ∀ (i : Nat) g h, gs.val[i]? = some g → r.2.1.val[i]? = some h →
        Short (spell g.name) → g.visibility = 0#u8 → g.lost_copy = .None →
          h.visibility = 0#u8 ∧ h.lost_copy = .None := by
  intro s sh gs v r ran i g h atG atH short visible clean
  obtain ⟨_,a,b,_,l,_,_,_,_,before,after,once,_,_,pending,all,src,dst⟩ := d ran trivial
  have list := bald_resolve_bind_undefined.pending_exact pending
  have few : ((alloc.vec.Vec.deref l).val.map (·.val)).Nodup := by
    rw [show (alloc.vec.Vec.deref l).val = l.val by simp [alloc.vec.Vec.deref],list]
    exact once.filter _
  have ia : i < a.val.length := by rw [← before.1]; exact (List.getElem?_eq_some_iff.mp atG).1
  have ib : i < b.val.length := by rw [← after.1]; exact (List.getElem?_eq_some_iff.mp atH).1
  have ca := List.getElem?_eq_getElem ia
  have cb := List.getElem?_eq_getElem ib
  obtain ⟨n,named,eq⟩ := (before.2 _ _ _ atG ca).spelt
  have unchanged : b.val[i] = a.val[i] := by
    rcases written static_ few all _ _ _ ca cb with same | ⟨_,_,_,_,_,_,step⟩
    · exact same.symm
    · rw [← eq] at short
      exact unchangedBind static_ gnu weak named short step
  have copyIn := src i g _ atG ca
  have copyOut := dst i h _ atH cb
  rw [unchanged] at copyOut
  exact ⟨copyOut.visibility.trans (copyIn.visibility.symm.trans visible),
    copyOut.clean.mpr (copyIn.clean.mp clean)⟩

#print axioms unchangedBind
#print axioms Linked.copied
#print axioms Copied.delivered
#print axioms fields
end LinkReference.Equivalence.DriverRefusalWork
