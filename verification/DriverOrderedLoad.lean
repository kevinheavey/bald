import DriverCallerSelection
import DriverScopeJoinRoute
import DriverEagerPopulationIntake

/-! Invert the successful serial workers *before* loading. The positions
are those of the command, even when both reads return the same provider.
The prepare_loaded proof needs the eager callbacks only on this pair. -/
namespace LinkReference.Equivalence.DriverOrderedLoad
open DriverProductionObserve DriverProductionRoot DriverScopeJoin
open DriverCallerSelection (eagerFront projected)
open DriverFreshExits (argv)
open DriverScopeDisk (first)
open DriverUnifiedScope (InputKind)
open DriverEagerPopulation (Fresh)
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

variable {T : LinkRoutes.Types} {ε G R D L : Type}
  {r : Native T ε G (DriverEagerPopulation.Prepared T.Object) R D L}
  {raw : G → Inputs T.Object} {fs : CoreLink.Files} {x : T.Settings} {k : InputKind} {g : G}
  {command : CoreLink.Files → List String → Option (T.Settings × List String)}
  {parse : T.Settings → Nat → String → ByteArray → Option T.Object}
  {stamp : Nat → T.Object → T.Object}

local notation "front" => eagerFront (T := T) command parse stamp

/-- Unlike Intake, this prefix has no continuation or load obligations. -/
structure Workers (r : Native T ε G (DriverEagerPopulation.Prepared T.Object) R D L)
    (raw : G → Inputs T.Object) (f : Front T) (fs : CoreLink.Files) (x : T.Settings)
    (k : InputKind) (g : G) : Prop where
  reads : DriverScopeDisk.Reads fs k
  opened : r.expand fs argv = .ok g
  serial : (r.expand fs argv).toOption.map (fun i => (r.settings i,raw i)) =
    ((groups f fs x).mapM id).map (x,·)

variable (h : Workers r raw (eagerFront command parse stamp) fs x k g)
include h

theorem pair :
    r.settings g = x ∧ expand front fs (r.settings g) paths = some (raw g) ∧
    ∃ a b, parse x 0 "a.o" (first k) = some a ∧
      parse x 1 "b.o" LinkShared.second = some b ∧
      raw g = [⟨"a.o",first k,stamp 0 a⟩,⟨"b.o",LinkShared.second,stamp 1 b⟩] := by
  have eq := h.serial
  rw [h.opened,serialGroups] at eq
  obtain ⟨us,run,same⟩ := Option.map_eq_some_iff.mp eq.symm
  have settings : x = r.settings g := congrArg Prod.fst same
  have rows : us = raw g := congrArg Prod.snd same
  subst us
  refine ⟨settings.symm,by rw [← settings]; exact run,?_⟩
  obtain ⟨len,atRow⟩ := expand_iff.mp run
  obtain ⟨u,a,readA,left,row⟩ := atRow 0 (by decide)
  obtain ⟨v,b,readB,right,col⟩ := atRow 1 (by decide)
  have hu : u = first k := Option.some.inj (readA.symm.trans h.reads.readA)
  have hv : v = LinkShared.second := Option.some.inj (readB.symm.trans h.reads.readB)
  subst u v
  obtain ⟨a,one,rfl⟩ := Option.map_eq_some_iff.mp left
  obtain ⟨b,two,rfl⟩ := Option.map_eq_some_iff.mp right
  refine ⟨a,b,one,two,?_⟩
  apply List.ext_getElem?
  rintro (_ | _ | i)
  · exact row
  · exact col
  · rw [List.getElem?_eq_none (by rw [len]; simp [paths])]
    rfl

variable {c : G → DriverEagerPopulation.Calls T.Object} {unsupported : ε}

local notation "s" => eagerSites r raw c unsupported

/-- The callback condition is on the two actual parse returns. There is
no need for a load law on unrelated groups, or even bind success here. -/
theorem ordered
    (ready : ∀ a b, parse x 0 "a.o" (first k) = some a →
      parse x 1 "b.o" LinkShared.second = some b → Fresh (c g) [stamp 0 a,stamp 1 b]) :
    ∃ p a b, parse x 0 "a.o" (first k) = some a ∧
      parse x 1 "b.o" LinkShared.second = some b ∧
      raw g = [⟨"a.o",first k,stamp 0 a⟩,⟨"b.o",LinkShared.second,stamp 1 b⟩] ∧
      (s).load g = .ok p ∧ (s).objects p = (raw g).map Raw.object ∧
      p.files = [stamp 0 a,stamp 1 b] ∧ p.fileIndices = [0,1] := by
  obtain ⟨_,_,a,b,one,two,rows⟩ := pair h
  have fresh : Fresh (c g) ((raw g).map Raw.object) := by
    rw [rows]
    exact ready a b one two
  obtain ⟨p,load,files,ids⟩ := eagerLoaded r raw c unsupported g fresh
  refine ⟨p,a,b,one,two,rows,load,files,?_,?_⟩
  · rw [rows] at files
    exact files
  · rw [ids,rows]; rfl

/-- Build the record used by the scope proof with the caller's own two
disk-dependent sites. The preparation and gates must refer to the very
population returned above. No assumption about execution.files, command
projection, or a successful resolution. -/
theorem execution
    (ready : ∀ a b, parse x 0 "a.o" (first k) = some a →
      parse x 1 "b.o" LinkShared.second = some b → Fresh (c g) [stamp 0 a,stamp 1 b])
    (u : Caller s) (t : LinkRoutes.Calls T)
    (start : u.run fs argv = (r.expand fs argv).bind (u.expanded fs))
    (next : u.expanded fs g = ((s).load g).bind r.finish)
    (later : ∀ p, (s).load g = .ok p →
      ∃ prep : DriverProductionObserve.Prepared (calls front t) (r.settings g) ((s).objects p),
        Gates s p prep) :
    ∃ e : Execution u (projected s raw front) t fs,
      e.g = g ∧ e.batch = raw g ∧ e.pop.fileIndices = [0,1] ∧
      ∃ a b, parse x 0 "a.o" (first k) = some a ∧
        parse x 1 "b.o" LinkShared.second = some b ∧ e.pop.files = [stamp 0 a,stamp 1 b] := by
  obtain ⟨p,a,b,one,two,_,load,files,objs,ids⟩ := ordered (unsupported := unsupported) h ready
  obtain ⟨prep,gates⟩ := later p load
  let caller : Native T ε G (DriverEagerPopulation.Prepared T.Object) R D L :=
    {s with run := u.run, expanded := u.expanded fs}
  let intake : Intake caller front fs x := {
    raw := raw
    run := start
    workers := h.serial
    expanded := by
      intro i hit
      cases Except.ok.inj (h.opened.symm.trans hit)
      exact next
    loaded := by
      intro i hit
      cases Except.ok.inj (h.opened.symm.trans hit)
      exact ⟨p,load,files⟩ }
  have cmd := DriverCallerSelection.commandOf intake (g := g) (pop := p) h.opened load
  exact ⟨⟨g,p,⟨start,h.opened,next,load⟩,cmd,raw g,(pair h).2.1,files,
    ⟨prep.shards,prep.dropped,prep.classes,prep.globals,prep.comdat,prep.classify,
      prep.off,prep.ordinary⟩,
    ⟨gates.globals,gates.comdat,gates.winners,gates.classify,gates.kept,gates.finish,
      gates.bind,gates.bound,gates.diagnose⟩⟩,
    rfl,rfl,ids,a,b,one,two,objs⟩

#print axioms pair
#print axioms ordered
#print axioms execution
end LinkReference.Equivalence.DriverOrderedLoad
