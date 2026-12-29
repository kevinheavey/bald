import DriverWinnerGate
import DriverComdatPrepPilot

/-! Compose the ordered population, phase-one scatter, COMDAT and guard
proofs on the positive disk. The remaining classification call is independent
of the winner projection. No repeat, renamed or downstream bind facts. -/
namespace LinkReference.Equivalence.DriverWinnerGate
open DriverProductionObserve (Native Entry Intake openedPair)
open DriverProductionRoot (Front calls)
open DriverProductionGuards (Inspect connect)
open DriverPositiveExample
open DriverFreshExits (argv)
open LinkRoutes (Types Calls)
open SystemLink (ObjectFile)
open SystemExample (b read_b)
open CoreLink (Files Snapshot)

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

variable {T : Types} {W ε G P R D L : Type}
  (a : DriverShardPrep.Gathering T W) (v : View T) (q : DriverComdatPrep.Projection T ε)
  (t : Calls T) (layout : T.Settings → Bool) (tests : Inspect T)
  {r : Native T ε G P R D L} {front : Front T} {fs : Files}
  {bytes : T.Object → ByteArray} {x : T.Settings} {route : String → Nat}

def base : Calls T :=
  DriverComdatPrep.table q (connect (DriverShardPrep.install a t) layout tests)

/-- Local obligations at the actual loaded population. Worker evidence
relates the returned object's symbols and scatter to the same successful
read. Neither name, shard, symbol position nor ID is prescribed. -/
structure Fork (r : Native T ε G P R D L) (bytes : T.Object → ByteArray)
    (route : String → Nat) (g : G) (pop : P) where
  worker : ∀ (i : Nat) u, (r.objects pop)[i]? = some u → ∀ path o,
    ObjectFile.read path (bytes u) = .ok o →
    v.symbols u = o.symbols ∧ DriverShardPrep.ReadRun a (r.settings g) route i u o
  globals : (r.globals pop).toOption = DriverShardPrep.gather a (r.settings g) (r.objects pop)
  branches : DriverComdatPrep.Branches T.Object ε
  mask : r.comdat pop =
    (DriverComdatPrep.dedup q.header branches (r.objects pop)).map q.pack
  mid : Site a v (base a q t layout tests) r g pop

/-- A concrete Prepared witness and the three corresponding Gates fields.
Only the independent class result is needed after the two fork returns. -/
theorem pilot (reads : DriverScopeDisk.Reads fs .caller)
    (workers : DriverProductionObserve.Reads front fs x bytes)
    (intake : Intake r front fs x) (transfer : DriverComdatPrep.Transfer q r fs bytes)
    (settings : ∀ state, (DriverGnuDomain.inv.interpret argv : Snapshot _).run fs = .ok state →
      layout x = state.job.gc)
    (forks : ∀ g pop, Entry r fs argv g pop →
      Nonempty (Fork a v q t layout tests r bytes route g pop)) :
    let c := base a q t layout tests
    ∃ g pop, Entry r fs argv g pop ∧ r.settings g = x ∧
      ∃ z d, r.globals pop = .ok z ∧ r.comdat pop = .ok d ∧
        Agreement v route (r.winners pop) ((install a v c).winners (r.settings g) (r.objects pop) d z) ∧
        ∀ classes, t.classify x (r.objects pop) d = some classes →
        ∃ p : DriverProductionObserve.Prepared (calls front (install a v c)) (r.settings g) (r.objects pop),
          r.globals pop = .ok p.shards ∧ r.comdat pop = .ok p.dropped ∧
          p.classes = classes ∧ Agreement v route (r.winners pop) p.winners := by
  let c := base a q t layout tests
  obtain ⟨g,pop,entered,cmd,mask,fast,kept,off,ordinary,_⟩ :=
    DriverComdatPrep.pilot q (DriverShardPrep.install a t) layout tests reads workers
      intake transfer settings
  obtain ⟨f⟩ := forks g pop entered
  obtain ⟨gg,pp,u,w,_,_,again,_,files,left,right,_⟩ :=
    openedPair c workers reads.readA reads.readB intake
  have groupEq := Except.ok.inj (again.opened.symm.trans entered.opened)
  subst g
  have popEq := Except.ok.inj (again.loaded.symm.trans entered.loaded)
  subst pop
  have first : ObjectFile.read "a.o" (bytes u) = .ok PC.a := by rw [left]; exact PC.read_a
  have second : ObjectFile.read "b.o" (bytes w) = .ok b := by rw [right]; exact read_b
  obtain ⟨symsA,runA⟩ := f.worker 0 u (by rw [files]; rfl) _ _ first
  obtain ⟨symsB,runB⟩ := f.worker 1 w (by rw [files]; rfl) _ _ second
  have l := DriverShardPrep.firstOne a (name := "_start") runA rfl rfl
  have rightRun := DriverShardPrep.firstOne a (name := "f") runB rfl rfl
  have site : DriverShardPrep.Site a r c gg pp := ⟨rfl,f.globals⟩
  obtain ⟨z,table,nativeZ,slices⟩ := DriverShardPrep.globals a site files l rightRun
  have nativeD : r.comdat pp = .ok (q.pack (DriverComdatPrep.untouched 2)) := by
    rw [f.mask,fast]
    rfl
  obtain ⟨ha,hb⟩ := DriverShardPrep.homes a l
  have syms : (r.objects pp).map v.symbols = [PC.a.symbols,b.symbols] := by
    rw [files]
    change [v.symbols u,v.symbols w] = _
    rw [symsA,symsB]
  have winners := beforeClassify f.mid nativeZ nativeD kept syms ha hb slices
  refine ⟨gg,pp,entered,cmd,z,_,nativeZ,nativeD,winners,?_⟩
  intro classes classified
  rw [← cmd] at classified
  let p : DriverProductionObserve.Prepared (calls front (install a v c)) (r.settings gg) (r.objects pp) :=
    ⟨z,_,classes,table,mask,classified,off,ordinary _⟩
  exact ⟨p,nativeZ,nativeD,rfl,winners⟩

#print axioms pilot
end LinkReference.Equivalence.DriverWinnerGate
