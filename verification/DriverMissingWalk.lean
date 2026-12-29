import DriverMissingWalkWork
import DriverShardPrep
import DriverMissingPairInput

/-! The renamed branch of DriverScopeJoin.Execution. Recover the ordered
worker inputs from the two reads. Use the native globals returned at the
same gate, before asking whether bind or diagnose returned. -/
namespace LinkReference.Equivalence.DriverMissingWalk
open DriverShardPrep (Gathering ReadRun firstOne valid gather bucket)
open DriverGnuDomain hiding argv
open DriverProductionObserve (Native paths)
open DriverProductionRoot (Front expand_iff)
open DriverScopeJoin (Caller Execution)
open SystemExample (b read_b)
open LinkRoutes (Types Calls)
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

variable {T : Types} {W : Type} (a : Gathering T W) {route : String → Nat}

theorem pair {x : T.Settings} {u v : T.Object}
    (left : ReadRun a x route 0 u MissingPair.a)
    (right : ReadRun a x route 1 v b) :
    ∃ z, gather a x [u,v] = some z ∧ ∀ s, s < 16 → a.rows z s = expected route s := by
  have l := firstOne a (name := "_start") left rfl rfl
  have r := firstOne a (name := "f") right rfl rfl
  have one : valid (a.header u) = true := by
    rw [l.header]
    change (true && true && (decide ((a.header u).strings ≤ 2147483647) || true)) = true
    simp
  have two : valid (a.header v) = true := by
    rw [r.header]
    change (true && true && (decide ((a.header v).strings ≤ 2147483647) || true)) = true
    simp
  obtain ⟨wl,hl,sl⟩ := l.scatter
  obtain ⟨wr,hr,sr⟩ := r.scatter
  refine ⟨a.join x [wl,wr],?_,?_⟩
  · have order : [u,v].indexed = [(0,u),(1,v)] := rfl
    simp [gather,order,one,two,List.mapM_cons,hl,hr,guard]
  · intro s hs
    rw [a.ordered _ _ _ hs,List.map_cons,List.map_cons,List.map_nil,
      sl.exactSlice s hs,sr.exactSlice s hs]
    change [bucket s 1 [route "_start",route "g"], bucket s 1 [route "f"]] = _
    simp [bucket,expected]

variable {ε G P R D L α β : Type} {r : Native T ε G P R D L}
  {c : Caller r} {f : Front T} {t : Calls T} {disk : CoreLink.Files}

/-- The projection of a completed shard job. The bounds are local to
the returned slices. The number observations distinguish symbol 1
in the two files, even if all three spellings collide in one shard. -/
structure Local (z : T.Shards) (route : String → Nat) (d : Data α β) : Prop where
  bounded : ∀ s, s < 16 → (d.rows s).length ≤ (a.rows z s).flatten.length
  start : d.Recorded (route "_start") 0 1 entry false
  use_ : d.Recorded (route "g") 0 2 missing true
  definition : d.Recorded (route "f") 1 1 provider false

theorem execution (e : Execution c f t disk)
    (diskA : disk.read "a.o" = some MissingPair.first)
    (diskB : disk.read "b.o" = some LinkShared.second)
    (gathered : t.globals (r.settings e.g) (r.objects e.pop) =
      gather a (r.settings e.g) (r.objects e.pop))
    (worker : ∀ (i : Nat) path bytes obj ref, paths[i]? = some path → disk.read path = some bytes →
      f.eager (r.settings e.g) i path bytes = some obj →
      SystemLink.ObjectFile.read path bytes = .ok ref →
      ReadRun a (r.settings e.g) route i obj ref)
    (data : T.Shards → Data α β) :
    let z := e.prep.shards
    let d := data z
    r.globals e.pop = .ok z ∧
    (∀ s, s < 16 → a.rows e.prep.shards s = expected route s) ∧
    ((∀ s, s < 16 → (d.rows s).length ≤ (a.rows z s).flatten.length) →
      d.globals.length + 3 < 2^32) ∧
    (Local a z route d → d.Ready route) := by
  obtain ⟨len,read⟩ := expand_iff.mp e.opened
  obtain ⟨ba,u,da,ea,ha⟩ := read 0 (by decide)
  obtain ⟨bb,v,db,eb,hb⟩ := read 1 (by decide)
  cases Option.some.inj (da.symm.trans diskA)
  cases Option.some.inj (db.symm.trans diskB)
  have files : r.objects e.pop = [u,v] := by
    rw [e.files]
    apply List.ext_getElem?
    intro i
    rw [List.getElem?_map]
    match i with
    | 0 => rw [ha]; rfl
    | 1 => rw [hb]; rfl
    | i+2 =>
      change e.batch.length = 2 at len
      rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by simp)]
      rfl
  obtain ⟨z,ok,rows⟩ := pair a (worker 0 _ _ _ _ rfl diskA ea MissingPair.read_a)
    (worker 1 _ _ _ _ rfl diskB eb read_b)
  have table : t.globals (r.settings e.g) (r.objects e.pop) = some e.prep.shards := e.prep.globals
  rw [← files,← gathered,table] at ok
  cases Option.some.inj ok
  refine ⟨e.gates.globals,rows,?_,?_⟩
  · intro bounded
    have limit := capacity (data e.prep.shards).rows (data e.prep.shards).copy
      (route := route) (fun s hs => by rw [← rows s hs]; exact bounded s hs)
    change (data e.prep.shards).globals.length ≤ 3 at limit
    omega
  · intro job
    exact Data.ready _ (fun s hs => by rw [← rows s hs]; exact job.bounded s hs)
      job.start job.use_ job.definition

#print axioms pair
#print axioms execution
end LinkReference.Equivalence.DriverMissingWalk
