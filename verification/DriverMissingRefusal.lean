import DriverScopeDiskMeaning
import DriverProductionObserveInput

/-! The renamed GNU pair on a disk with arbitrary other paths. Reconstruct
the program needed by the translated diagnostic from the actual population.
The prefix also determines whether the binder stopped before diagnosis. -/
namespace LinkReference.Equivalence.DriverMissingRefusal
open DriverProductionRoot DriverProductionObserve
open DriverGnuDomain hiding argv
open DriverFreshExits (argv)
open LinkRoutes (Types Calls)
set_option maxRecDepth 16384

variable {T : Types} {ε G P R D L : Type} {d : CoreLink.Files}
  {front : Front T} {tail : Calls T} {r : Native T ε G P R D L}
  {g : G} {pop : P} {x : T.Settings}

/-- Keep order, origins, and even the possibility of a failed worker. -/
theorem sameBatch (reads : DriverScopeDisk.Reads d .renamed) (f : Front T) (s : T.Settings) :
    expand f d s paths = expand f MissingPair.files s paths := by
  unfold expand
  congr 1
  funext i
  have eq : d.read (paths.get i) = MissingPair.files.read (paths.get i) := by
    have mem := List.get_mem paths i
    simp only [paths,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with a | b
    · rw [a,reads.readA]; rfl
    · rw [b,reads.readB]; rfl
  unfold worker
  simp only [eq]

/-- The native binding and live mask on the successful arm. -/
def selected (r : Native T ε G P R D L) (g : G) (pop : P) (a : R) : DriverProductionRoot.Program T :=
  ⟨r.settings g,r.objects pop,r.binding a,r.kept a⟩

variable {p : DriverProductionObserve.Prepared (calls front tail) (r.settings g) (r.objects pop)}

/-- The two local fork results fix the entire remaining selection.
No successful bind, Stage.inputs, or undefined result is needed. -/
theorem prefixAt {fs : CoreLink.Files} {us : Inputs T.Object}
    (cmd : front.command fs argv = some (r.settings g,paths))
    (batch : expand front fs (r.settings g) paths = some us)
    (objects : r.objects pop = us.map Raw.object)
    (gates : Gates r pop p) :
    LinkRoutes.Stage.inputs (calls front tail) fs argv =
      (r.bind pop).toOption.map (selected r g pop) := by
  have start := DriverProductionRoot.inputs front tail cmd batch p.off
  change LinkRoutes.Stage.inputs _ _ _ = _ at start
  rw [start]
  have drop : tail.comdat (r.settings g) (r.objects pop) = some p.dropped := p.comdat
  have shards : tail.globals (r.settings g) (r.objects pop) = some p.shards := p.globals
  erw [← objects]
  simp only [drop,shards,Option.bind_eq_bind,Option.pure_def]
  change (tail.bind _ _ _ p.winners).bind _ = _
  have bind : tail.bind (r.settings g) (r.objects pop) p.dropped p.winners =
      (r.bind pop).toOption.map r.binding := gates.bind
  rw [bind]
  cases h : r.bind pop with
  | error => rfl
  | ok a =>
    have kept : r.kept a = tail.kept p.dropped := gates.kept a h
    simp only [Except.toOption,Option.map_some,Option.bind,selected,kept]

/-- This supplies the fixed-snapshot selection used by DriverRefusalReturns
and the actual-disk selection with exactly the same program. The command
equations are the two instances of DriverReadJoin.interpreted. -/
theorem prefixes (reads : DriverScopeDisk.Reads d .renamed)
    (cmd : front.command d argv = some (x,paths))
    (original : front.command MissingPair.files argv = some (x,paths))
    (raw : G → Inputs T.Object)
    (workers : (r.expand d argv).toOption.map (fun group => (r.settings group,raw group)) =
      ((groups front d x).mapM id).map (x,·))
    (opened : r.expand d argv = .ok g)
    (loaded : r.objects pop = (raw g).map Raw.object)
    (gates : Gates r pop p) :
    let answer := (r.bind pop).toOption.map (selected r g pop)
    LinkRoutes.Stage.inputs (calls front tail) d argv = answer ∧
    LinkRoutes.Stage.inputs (calls front tail) MissingPair.files argv = answer := by
  rw [opened,serialGroups] at workers
  obtain ⟨us,batch,eq⟩ := Option.map_eq_some_iff.mp workers.symm
  have setting : x = r.settings g := congrArg Prod.fst eq
  have same : us = raw g := congrArg Prod.snd eq
  subst x us
  exact ⟨prefixAt cmd batch loaded gates,
    prefixAt original ((sameBatch reads front _).symm.trans batch) loaded gates⟩

/-- Keep the exact hypothesis from the renamed arm of obligations_iff. -/
theorem boundary (reads : DriverScopeDisk.Reads d .renamed) :
    ClashesFor inv d argv ↔ System.beyond MissingPair.inputs MissingPair.program = none := by
  have scope : DriverScopeDisk.Scope d argv := ⟨rfl,_,reads⟩
  have cases_ := DriverScopeDisk.casesOf scope
  rw [reads.kind] at cases_
  exact ⟨fun h => (DriverScopeDisk.meant_iff scope).mp (.inr h) reads.kind,
    fun h => .missing (cases_.2.mpr h) MissingPair.rooted.atom MissingPair.rooted.reloc
      MissingPair.rooted.real MissingPair.lacks⟩

#print axioms sameBatch
#print axioms prefixAt
#print axioms prefixes
#print axioms boundary
end LinkReference.Equivalence.DriverMissingRefusal
