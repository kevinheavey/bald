import DriverWinnerGateRows

/-! Discharge the winner equation in DriverProductionObserve.Gates and
DriverSuccessGates.Forks. The native observation is the ordered publication
of the shard regions. The outstanding Rust obligations are the local
numbering and walk transitions, visibility of writes and publication.
No equation between the two winner calls is an input. -/
namespace LinkReference.Equivalence.DriverWinnerGate
open LinkRoutes (Types Calls)
open DriverProductionObserve (Native)
open DriverProductionRoot (Front calls)
open DriverPositiveExample
open SystemExample (b)

def idAt (cs : Index) (p : Position) := cs.findIdx? (fun c => c.slots.contains p)

def Exact (cs : Index) (a b : Nat) : Prop :=
  let i := if a ≤ b then 0 else 1
  let j := if a ≤ b then 1 else 0
  cs.length = 2 ∧ i ≠ j ∧
  idAt cs (0,1) = some i ∧ idAt cs (0,2) = some j ∧ idAt cs (1,1) = some j ∧
  cs[i]?.bind Cell.winner = some (0,1) ∧ cs[j]?.bind Cell.winner = some (1,1)

theorem exactResult (a b : Nat) (h : String → UInt64) : Exact (result a b h) a b := by
  unfold result Exact
  split <;> exact ⟨rfl,by decide,rfl,rfl,rfl,rfl,rfl⟩

variable {T : Types} {W ε G P R D L : Type}
  (a : DriverShardPrep.Gathering T W) (v : View T) (t : Calls T)
  (r : Native T ε G P R D L) (g : G) (pop : P)

/-- Local observations at resolve_mid_exclusions. The first pass records
local IDs for every occurrence. The walk uses these integers, with no
second hash lookup. Publication concatenates the regions in shard order.
Only the successful globals and COMDAT returns constrain these calls. -/
structure Site where
  numbered : Nat → Index × List (Nat × Row)
  region : Nat → Index
  numbering : ∀ z d, r.globals pop = .ok z → r.comdat pop = .ok d →
    ∀ s, s < 16 → ∀ xs, inputs a v t (r.settings g) (r.objects pop) d z s = some xs →
    numbered s = xs.foldl number ([],[])
  walk : ∀ s, s < 16 → region s = (numbered s).2.foldl
    (fun acc p => acc.modify p.1 (fun c => visit c p.2)) (numbered s).1
  publish : r.winners pop = v.pack ((List.range 16).flatMap region)

variable {a v t r g pop} {front : Front T} {route : String → Nat}

theorem native (site : Site a v t r g pop) {z d} {xs : Nat → List Row}
    (globals : r.globals pop = .ok z) (mask : r.comdat pop = .ok d)
    (read : ∀ s, s < 16 → inputs a v t (r.settings g) (r.objects pop) d z s = some (xs s)) :
    r.winners pop = v.pack (collect walkShard xs) := by
  rw [site.publish]
  apply congrArg v.pack
  apply congrArg List.flatten
  apply List.map_congr_left
  intro s hs
  have lt := List.mem_range.mp hs
  rw [site.walk s lt,site.numbering _ _ globals mask s lt _ (read s lt)]
  rfl

/-- Equality of the carrier as consumed by bind, and of the actual global
IDs and physical winner indices observed in each projection. -/
def Agreement (v : View T) (route : String → Nat) (w y : T.Winners) : Prop :=
  w = y ∧ Exact (v.inspect w) (route "_start") (route "f") ∧
    Exact (v.inspect y) (route "_start") (route "f")

theorem beforeClassify (site : Site a v t r g pop)
    {z : T.Shards} {d : T.Dropped}
    (globals : r.globals pop = .ok z) (mask : r.comdat pop = .ok d)
    (live : t.kept d = fun _ _ => true)
    (files : (r.objects pop).map v.symbols = [PC.a.symbols,b.symbols])
    (ha : route "_start" < 16) (hb : route "f" < 16)
    (slices : ∀ s, s < 16 → a.rows z s = DriverShardPrep.expected route s) :
    Agreement v route (r.winners pop) ((install a v t).winners (r.settings g) (r.objects pop) d z) := by
  let h := v.confirm (r.settings g)
  let xs := pairRows (route "_start") (route "f") h
  have read : ∀ s, s < 16 →
      inputs a v t (r.settings g) (r.objects pop) d z s = some (xs s) := by
    intro s hs
    unfold DriverWinnerGate.inputs
    rw [live,files,slices s hs]
    exact decoded route h s
  have table := installed a v t read
  obtain ⟨same,ids⟩ := indices ha hb h
  unfold Agreement
  rw [native site globals mask read,table,show collect walkShard xs = _ from same,ids,v.copy]
  exact ⟨rfl,exactResult _ _ _,exactResult _ _ _⟩

theorem gate (site : Site a v t r g pop)
    (p : DriverProductionObserve.Prepared (calls front (install a v t)) (r.settings g) (r.objects pop))
    (globals : r.globals pop = .ok p.shards) (mask : r.comdat pop = .ok p.dropped)
    (live : t.kept p.dropped = fun _ _ => true)
    (files : (r.objects pop).map v.symbols = [PC.a.symbols,b.symbols])
    (ha : route "_start" < 16) (hb : route "f" < 16)
    (slices : ∀ s, s < 16 → a.rows p.shards s = DriverShardPrep.expected route s) :
    Agreement v route (r.winners pop) p.winners :=
  beforeClassify site globals mask live files ha hb slices

#print axioms beforeClassify
#print axioms exactResult
#print axioms native
#print axioms gate
end LinkReference.Equivalence.DriverWinnerGate
