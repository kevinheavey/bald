import DriverComdatPrepExtract
import DriverComdatPrepSites
import DriverProductionGuardsCalls
import DriverProductionObserveInput
import DriverScopeDisk

/-! One pair of reads, including the repeated provider and renamed
caller. Transfer only group provenance and the name observation from
the worker. The runner and the resolution after binding stay external. -/
namespace LinkReference.Equivalence.DriverComdatPrep
open DriverScopeDisk (first objectA)
open DriverUnifiedScope (InputKind)
open DriverPositiveExample
open DriverGnuDomain hiding argv
open DriverProductionRoot (Front calls between)
open DriverProductionObserve (Native Entry Intake openedPair)
open DriverProductionGuards (Inspect connect)
open DriverFreshExits (argv)
open SystemLink (ObjectFile)
open CoreLink (Files Snapshot)
open LinkRoutes (Types Calls)

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

variable {k : InputKind} {fs : Files}

theorem readFirst (k : InputKind) : ObjectFile.read "a.o" (first k) = .ok (objectA k) := by
  cases k
  · exact PC.read_a
  · exact Clash.read_a
  · exact MissingPair.read_a

theorem cleanPair (k : InputKind) : Clean (objectA k) ∧ Clean SystemExample.b := by
  cases k <;> exact ⟨⟨rfl,rfl,by kernel_rfl⟩,⟨rfl,rfl,by kernel_rfl⟩⟩

/-- A direct check of the parsed fields independent of any native
projection. In particular the two copies of b have separate masks. -/
theorem disk {ε : Type} (reads : DriverScopeDisk.Reads fs k) (b : Branches ObjectFile ε) :
    (do
      let a ← fs.read "a.o"
      let z ← fs.read "b.o"
      let u ← (ObjectFile.read "a.o" a).toOption
      let v ← (ObjectFile.read "b.o" z).toOption
      (dedup reference b [u,v]).toOption) = some (untouched 2) := by
  have run : dedup reference b [objectA k,SystemExample.b] = .ok (untouched 2) := by
    apply extracted
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro _ (rfl | rfl)
    · exact (cleanPair k).1
    · exact (cleanPair k).2
  simp only [reads.readA,reads.readB,Option.bind_eq_bind,Option.bind_some,
    readFirst,SystemExample.read_b,Except.toOption,run]

variable {T : Types} {ε G P R D L : Type}
  {front : Front T} {x : T.Settings} {bytes : T.Object → ByteArray}
  {r : Native T ε G P R D L}

/-- Worker projection only for objects actually loaded. This doesn't
ask for group emptiness, a mask, or a successful resolution. -/
def Transfer (q : Projection T ε) (r : Native T ε G P R D L) (fs : Files)
    (bytes : T.Object → ByteArray) : Prop :=
  ∀ g, r.expand fs argv = .ok g → ∀ pop, r.load g = .ok pop →
    ∀ u ∈ r.objects pop, ∀ path f, ObjectFile.read path (bytes u) = .ok f →
      Extracted (q.header u) f

/-- The settings projection reads the GC flag of the interpreted job.
Only globals and classes are still needed to construct Prepared. -/
theorem pilot (q : Projection T ε) (t : Calls T) (layout : T.Settings → Bool)
    (tests : Inspect T) (reads : DriverScopeDisk.Reads fs k)
    (workers : DriverProductionObserve.Reads front fs x bytes)
    (intake : Intake r front fs x) (transfer : Transfer q r fs bytes)
    (settings : ∀ state, (inv.interpret argv : Snapshot _).run fs = .ok state →
      layout x = state.job.gc) :
    let c := calls front (table q (connect t layout tests))
    ∃ g pop, Entry r fs argv g pop ∧ r.settings g = x ∧
      let us := r.objects pop
      let d := q.pack (untouched 2)
      c.comdat (r.settings g) us = some d ∧
      (∀ native : Branches T.Object ε, dedup q.header native us = .ok (untouched 2)) ∧
      c.kept d = (fun _ _ => true) ∧ c.collects (r.settings g) = false ∧
      (∀ w, c.overlaps (r.settings g) us w = false) ∧
      ∀ shards classes, t.globals (r.settings g) us = some shards →
        t.classify (r.settings g) us d = some classes →
        ∃ p : DriverProductionObserve.Prepared c (r.settings g) us,
          p.dropped = d ∧ p.shards = shards ∧ p.classes = classes := by
  obtain ⟨g,pop,u,v,_,_,entry,cmd,objs,a,z,_⟩ :=
    openedPair (table q (connect t layout tests)) workers reads.readA reads.readB intake
  have copy := transfer g entry.opened pop entry.loaded
  rw [objs] at copy
  have plain : ∀ y ∈ [u,v], Plain (q.header y) := by
    intro y mem
    rcases List.mem_cons.mp mem with eq | tail
    · subst y
      exact (copy _ mem "a.o" (objectA k) (by rw [a,readFirst])).plain (cleanPair k).1
    · have eq := List.mem_singleton.mp tail
      subst y
      exact (copy _ mem "b.o" SystemExample.b (by rw [z,SystemExample.read_b])).plain (cleanPair k).2
  have off : layout x = false :=
    (settings _ (DriverScopeDisk.parsed fs)).trans (by kernel_rfl)
  obtain ⟨ok,live⟩ := prepareMask q (connect t layout tests) (x := x) plain (by change 2 ≤ 64; decide)
  refine ⟨g,pop,entry,cmd,?_⟩
  dsimp only
  rw [cmd,objs]
  have ordinary (w : T.Winners) : (connect t layout tests).overlaps x [u,v] w = false := by
    change DriverProductionGuards.earlyArm (layout x) _ = false
    rw [off]
    rfl
  refine ⟨ok,fun native => fast native plain,live,off,ordinary,?_⟩
  intro shards classes globals classify
  exact ⟨⟨shards,_,classes,globals,ok,classify,off,ordinary _⟩,rfl,rfl,rfl⟩

#print axioms readFirst
#print axioms cleanPair
#print axioms disk
#print axioms pilot
end LinkReference.Equivalence.DriverComdatPrep
