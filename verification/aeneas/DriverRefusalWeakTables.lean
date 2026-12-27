import DriverRefusalWeakBind
import DriverRefusalWeakRows
import DriverRefusalWeakPrefix

/-! Number stability, spelling, rank and strong-file transport. The
joined walk and the gathered candidates share the same pre-settle rows. -/
open Aeneas Aeneas.Std Result BindFinish DriverResolvedStrong
namespace LinkReference.Equivalence.DriverRefusalWeak
open DriverProductionRefusal DriverDiagClosed
open bald_resolve_walk (Inputs Contents places spelling nameAt)
open bald_resolve_assign (Tabled At Three)
open Relr.Elf.Objects (FileInfo)
open bald_undefined_diagnose DriverDiagLive
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
variable {α δ ρ σ : Type} [SharedTypes.Foreign α] [bald_undefined_diagnose.Foreign δ]
  [bald_resolve_walk.Foreign ρ] [bald_resolve_assign.Foreign σ]
  {p : BaldStage.Program α} {j : Job δ}

structure Tables (σ : Type) [bald_resolve_assign.Foreign σ] (b : Batch ρ p) (j : Job δ) where
  spell : bald_resolve_assign.bald_global_name.ShortBytes (σ := σ) → List Nat
  look : bald_resolve_assign.bald_resolve_names.NameIndex (σ := σ) → List Nat → Option Nat
  base : Nat → Nat
  before : List (Assign.Global (σ := σ))
  after : List (Assign.Global (σ := σ))
  initial : bald_resolve_assign.bald_resolve_names.NameIndex (σ := σ)
  final : bald_resolve_assign.bald_resolve_names.NameIndex (σ := σ)
  may : List Nat → Prop
  must : List Nat → Prop
  tabled : Tabled look spell initial before
  joined : Joined spell b.read base b.shown before
  encoded : ∀ sh n h g, b.shown sh n = some h → before[base sh + n]? = some g → g.strong = h.strong
  done : bald_resolve_assign.Settled look spell may must true [] initial before final after
  kept : ∀ n g, Short n → ¬ Three n → At look initial before n = some g →
    ∃ h, At look final after n = some h ∧ h.def = g.def ∧ h.strong = g.strong
  previous : ∀ n i, look final n = some i → ¬ Three n → ∃ g, At look initial before n = some g
  room : after.length < 2^32
  carried : Carried spell after b.inputs b.on base p.files p.binding
  same : Projection p j

variable {b : Batch ρ p}

/-- Only the translated calls, the copies and the callback contracts are
inputs. No post-settle facts about the missing row are requested. -/
def produce [bald_resolve_assign.Calls σ] {τ O S : Type}
    [bald_resolve_bind_undefined.Foreign τ] [bald_resolve_bind_undefined.Calls τ]
    {inst : bald_resolve_assign.order.Others (σ := σ) O}
    {inner : bald_resolve_bind_undefined.bind.Surroundings (σ := τ) S}
    {rules : bald_resolve_bind_undefined.bind.Rules} {marks : List Nat → Prop}
    {spell : bald_resolve_assign.bald_global_name.ShortBytes (σ := σ) → List Nat}
    {look : bald_resolve_assign.bald_resolve_names.NameIndex (σ := σ) → List Nat → Option Nat}
    {keys : bald_resolve_assign.bald_input_name.NameHashKeys (σ := σ)}
    {plan : bald_resolve_assign.order.Plan} {arena shards values s r base}
    {gs : alloc.vec.Vec (Assign.Global (σ := σ))}
    (static_ : bald_resolve_bind_undefined.Static inner rules)
    (gnu : rules.symbols.ld_lld = false) (weak : rules.symbols.weak_unresolved = false)
    (delivered : Delivered inst inner rules marks spell)
    (finds : bald_resolve_assign.Finds look spell keys) (idle : bald_resolve_assign.Idle inst)
    (few : gs.val.length + 3 + plan.numbers.val.length + plan.forced.val.length < 2^32)
    (tabled : Tabled look spell shards gs.val) (joined : Joined spell b.read base b.shown gs.val)
    (encoded : ∀ sh n h g, b.shown sh n = some h → gs.val[base sh + n]? = some g → g.strong = h.strong)
    (bounds : plan.bounds = true) (free : plan.numbers.val = []) (none : plan.forced.val = [])
    (ran : bald_resolve_assign.order.settle inst arena shards gs values keys plan s = ok r)
    (carried : Carried spell r.2.2.1.val b.inputs b.on base p.files p.binding)
    (same : Projection p j) : Tables σ b j := by
  have cb : bald_resolve_assign.Binds inst spell bald_resolve_bind_undefined.Reserved (fun n => bald_resolve_bind_undefined.Sure rules n ∨ marks n) := binds static_ (handled delivered)
  have done := (bald_resolve_assign.settled finds idle cb few tabled ran).1
  rw [bounds,free] at done
  have keep := retain finds idle cb (preserves static_ gnu weak delivered) few tabled ran
  refine ⟨spell,look,base,_,_,_,_,_,_,tabled,joined,encoded,done,?_,?_,keep.1,carried,same⟩
  intro n g short freeName old
  exact keep.2 n g short freeName
    (by rw [free]; rfl) (by simp [none]) old
  intro n i hit other
  exact DriverProductionEligibility.previous finds idle cb few tabled ran hit (fun _ => other)
    (by rw [free]; rfl) (by simp [none])

namespace Tables
variable (t : Tables σ b j)

theorem copy {k : Nat} {g} (hit : t.after[k]? = some g) :
    ∃ y, j.res.globals.val[k]? = some y ∧ y.rank = g.rank ∧ y.strong = g.strong ∧
      (y.def = .WeakUndef ↔ last g.def = .WeakUndef) := by
  have inside : k < j.res.globals.val.length := by
    rw [t.same.size,t.carried.size]; exact (List.getElem?_eq_some_iff.mp hit).1
  have here := List.getElem?_eq_getElem inside
  obtain ⟨_,slot,r,s,_,d⟩ := t.same.globals _ _ here
  obtain ⟨e,rank,strong,_⟩ := t.carried.global _ _ _ hit slot
  exact ⟨_,here,r.symm.trans rank,s.symm.trans strong,by rw [← d,e]⟩

theorem prefixOK {β : Type} [bald_resolve_shard_state.Foreign β]
    {tables : List (DriverProductionEligibility.ShardTable β)} {out lists}
    (ids : Gathered j t.before.length tables out lists)
    (ranks : ((tables.flatMap (·.val)).map (·.rank)) = t.before.map (·.rank))
    (few : t.before.length < 2^32) : DriverDiagnosticRoom.checkedPrefix j.res = true := by
  apply restPrefix ids.placed (by rw [ids.size]; exact few) ids.gather (by rw [ids.size]; exact ids.indices)
  intro i a y ha hy zero
  have same := congrArg (fun xs : List Std.U8 => xs[i]?) ranks
  simp only [List.getElem?_map,ha,Option.map_some] at same
  obtain ⟨g,hg,eq⟩ := Option.map_eq_some_iff.mp same.symm
  rw [← eq]
  have found := (t.tabled (t.spell g.name) i).mpr ⟨g,hg,rfl⟩
  have old : At t.look t.initial t.before (t.spell g.name) = some g := by rw [At,found]; exact hg
  have now := t.done.numbers _ _ found
  have check : ∀ h, At t.look t.final t.after (t.spell g.name) = some h → h.rank = 0#u8 := by
    intro h get
    rw [At,now,Option.bind_some] at get
    obtain ⟨_,row,level,_⟩ := t.copy get
    cases Option.some.inj (row.symm.trans hy)
    exact level.symm.trans zero
  by_contra nz
  by_cases own : Three (t.spell g.name)
  · obtain ⟨h,get,_,level⟩ := t.done.own rfl _ own
    exact absurd ((check h get).symm.trans level) (by decide)
  · obtain ⟨h,get,_,level⟩ := t.done.object _ _ (fun _ => own) rfl old nz
    exact nz (level.symm.trans (check h get))

#print axioms prefixOK
end Tables
#print axioms produce
end LinkReference.Equivalence.DriverRefusalWeak
