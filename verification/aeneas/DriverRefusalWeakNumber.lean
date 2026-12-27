import DriverRefusalWeakSlot
import ShardTable

/-! Trace the actual Names.number operand through the successful walk,
including the callback's file cursor. The load/store model still needs
publication of the atomic cells to the post-resolve vector. -/
namespace LinkReference.Equivalence.DriverRefusalWeak
open Aeneas Aeneas.Std Result bald_resolve_walk DriverDiagClosed
variable {ρ T : Type} [bald_resolve_walk.Foreign ρ]
  {inst : Table (σ := ρ) T} {on : bald_resolve_walk.Contents}
  {inv : T → Option Nat → List Place → Prop}
  {ns : region.Names (σ := ρ)} {base : Std.U32}
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-- Adapter between the generic walk's Table and the region method.
No global number, symbol index or post-walk slot is prescribed. -/
def Numbers (inst : Table (σ := ρ) T) (inv : T → Option Nat → List Place → Prop)
    (ns : region.Names (σ := ρ)) (base : Std.U32) : Prop :=
  ∀ t done f a o t', inv t (some f.val) done → inst.number t f a = ok (o,t') →
    ∃ here, hereOf ns f.val = some here ∧ ns.number here base a = ok o

theorem numbers (ns : region.Names (σ := ρ)) (sh : Std.Usize) (base : Std.U32)
    (lld exclude : Bool) :
    Numbers (table ns sh base lld exclude)
      (fun t cur _ => FirstWrites.Fits t.cells t.ready ∧ ∀ f, cur = some f → hereOf ns f = some t.here)
      ns base := by
  intro t done f a o t' h run
  obtain ⟨v,get,last⟩ := PartialLoop.bound run
  obtain ⟨rfl,_⟩ : (v,t) = (o,t') := by simpa using last
  exact ⟨_,h.2 _ rfl,get⟩

private def Reads (ns : region.Names (σ := ρ)) (base : Std.U32) (on : bald_resolve_walk.Contents)
    (done : List Place) :=
  ∀ q ∈ done, ∃ here a, hereOf ns q.1 = some here ∧ a.val = q.2 ∧
    ns.number here base a = ok (on.at_ q.1 q.2)

private theorem tracked {does shows} (laws : LawfulFor does inst on shows inv)
    (cb : Numbers inst inv ns base) :
    LawfulFor does inst on shows (fun t cur done => inv t cur done ∧ Reads ns base on done) where
  enter t cur done f r t' h run := by
    obtain ⟨x,y,z⟩ := laws.enter _ _ _ _ _ _ h.1 run
    exact ⟨x,y,z,h.2⟩
  excludes t done f b h run := laws.excludes _ _ _ _ h.1 run
  number t done f a o t' h new run := by
    obtain ⟨rfl,y,z,v⟩ := laws.number _ _ _ _ _ _ h.1 new run
    refine ⟨rfl,y,z,v,?_⟩
    intro q mem
    rcases List.mem_append.mp mem with m | m
    · exact h.2 q m
    · cases List.mem_singleton.mp m
      obtain ⟨here,x,get⟩ := cb _ _ _ _ _ _ h.1 run
      exact ⟨here,a,x,rfl,get⟩
  global t done f a g back h mem run := by
    obtain ⟨old,write⟩ := laws.global _ _ _ _ _ _ h.1 mem run
    refine ⟨old,fun g' same more => ?_⟩
    obtain ⟨next,w⟩ := write g' same more
    exact ⟨⟨next,h.2⟩,w⟩

theorem numbered {inputs : Inputs (σ := ρ)} {infos read shown}
    (job : WalkJob inputs on infos read shown) (cb : Numbers job.inst job.Inv ns base)
    {q} (place : q ∈ places on inputs.files.val.length) :
    ∃ here occ slot said, hereOf ns q.1 = some here ∧
      Numbered ns here base q.2 (on.at_ q.1 q.2) occ slot said := by
  obtain ⟨_,_,_,_,_,all⟩ := walk_exact (tracked job.laws cb) job.steady job.plain job.few
    ⟨job.inv,by simp [Reads]⟩ job.clear job.ran
  obtain ⟨here,a,src,eq,get⟩ := all q place
  obtain ⟨occ,slot,said,n⟩ := number_exact get
  exact ⟨here,occ,slot,said,src,eq ▸ n⟩

#print axioms numbers
#print axioms numbered
end LinkReference.Equivalence.DriverRefusalWeak
