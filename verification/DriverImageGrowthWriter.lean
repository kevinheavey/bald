import DriverImageGrowth
import DriverProductionObserveCalls
import DriverScopeJoinMeaning

/-! Consume the placement and addresses of the same writer. The caller
still owes their projection from Rust and the other Image checks. -/
namespace LinkReference.Equivalence.DriverImageGrowth
open SystemLink.Meaning DriverPositiveExample DriverProductionObserve
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

structure Assignment where
  rooms : List Nat
  names : List (String × Nat)
  other : SystemLink.Meaning.Places

/-- Decode ordinary PlacementTarget values only. A missing room or a
merge or unwind tag must not silently drop a contribution. -/
def resolve (rooms : List Nat) (r : Section × Nat × Nat) : Option (Section × Nat) := do
  let (s,target,offset) := r
  guard (2 < target && target < 2^32)
  let base ← rooms[2^32-1-target]?
  return (s,base+offset)

def install (a : Assignment) (rows : List (Section × Nat)) : SystemLink.Meaning.Places :=
  {a.other with base := .ofList rows, edge := .ofList a.names}

theorem named {a : Assignment} {name : String} {v : Nat}
    (unique : (a.names.map Prod.fst).Nodup) (mem : (name,v) ∈ a.names)
    (rows : List (Section × Nat)) : (install a rows).edge[name]? = some v := by
  apply Std.HashMap.getElem?_ofList_of_mem (k := name) (by simp) _ mem
  exact (List.pairwise_map.mp unique).imp fun ne => beq_eq_false_iff_ne.mpr ne

/-- The six stores in the serial GNU path. Keep the assigned addresses
symbolic, including the address of the zero-length room. -/
theorem serialRows {ts : List Table} {rooms : List Nat} {x y z : Nat} {tail : List Nat}
    (stores : ts = [
      filled 8 [(1,4294967295,0),(3,4294967294,0),(4,4294967293,0)],
      filled 6 [(1,4294967295,8),(2,4294967294,1),(3,4294967293,0)]])
    (storage : rooms = x :: y :: z :: tail) :
    FromStores ts ∧ (occupied ts).mapM (resolve rooms) =
      some [((0,1),x),((0,3),y),((0,4),z),((1,1),x+8),((1,2),y+1),((1,3),z)] := by
  subst rooms
  refine ⟨⟨_,_,stores,?_⟩,?_⟩
  · rw [DriverNoGrowPair.positions]
    exact List.Perm.refl _
  · rw [stores]
    rfl

variable {T : LinkRoutes.Types} {ε G P R D L : Type} {c : LinkRoutes.Calls T}
  {x : T.Settings} {us : List T.Object} {r : Sites T ε G P R D L}
  {p : DriverProductionObserve.Prepared c x us} {b : R} {d : D}

/-- The projections are fixed on the same shape and address types
passed to the jobs. The growth proof has no parameter for a hand-picked
extension, alternative image, or reference placement. -/
theorem writer (tables : T.Shape → List Table) (assigned : T.Addresses → Assignment)
    (o : Output r p b d)
    (stores : FromStores (tables (r.frames o.native)))
    {rows : List (Section × Nat)}
    (decoded : (occupied (tables (r.frames o.native))).mapM
      (resolve (assigned (r.addresses o.native)).rooms) = some rows)
    (startup : Nat)
    (empty : (assigned o.plan.addresses).other.startup = some (startup,startup))
    (headers : DriverOpenStatic.Headers o.jobs.image)
    (kind : Relr.Elf.number o.jobs.image 16 2 = 2)
    (interp : DriverNoInterpreter.NoInterp o.jobs.image)
    (count : (assigned o.plan.addresses).other.count = 0)
    (bare : DriverTraceOwes.noHeader o.jobs.image = true)
    (fields : ∀ f, File.open o.jobs.image (assigned o.plan.addresses).other.startup = .ok f →
      let k : Case := ⟨PC.program,install (assigned o.plan.addresses) rows,f⟩
      DriverOwesJoin.Layout k ∧ DriverOwesJoin.Contents k ∧ k.startsAndStops = true) :
    r.checked d = .ok o.jobs.image ∧
      ∃ i : DriverScopeJoin.Image o.jobs.image,
        i.extra = added (tables o.plan.frames) ∧
        ((occupied (tables o.plan.frames)).mapM
          (resolve (assigned o.plan.addresses).rooms)).map (install (assigned o.plan.addresses)) =
          some i.places ∧
        ∀ name v, ((assigned o.plan.addresses).names.map Prod.fst).Nodup →
          (name,v) ∈ (assigned o.plan.addresses).names → i.places.edge[name]? = some v := by
  rw [o.frames] at stores decoded
  rw [o.addresses] at decoded
  obtain ⟨ok,same⟩ := stores.growth
  let i : DriverScopeJoin.Image o.jobs.image :=
    ⟨added (tables o.plan.frames),install (assigned o.plan.addresses) rows,
      startup,ok,empty,headers,kind,interp,count,bare,by rw [same]; exact fields⟩
  refine ⟨o.result,i,rfl,?_,fun _ _ unique mem => named unique mem rows⟩
  rw [decoded]
  rfl

#print axioms named
#print axioms serialRows
#print axioms writer
end LinkReference.Equivalence.DriverImageGrowth
