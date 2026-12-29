import DriverProductionObserveInput
import DriverScopeDiskMeaning

/-! Positive selection at the interface of DriverSuccessGates.Delivered.disk.
The command projection reads the native batch. It does not run a second
argument decoder. The workers and the materializer still owe Intake. -/
namespace LinkReference.Equivalence.DriverCallerSelection
open DriverProductionObserve DriverProductionRoot
open DriverFreshExits (argv)
open DriverPositiveExample
open DriverPositiveExample.PC (first)
open CoreLink (Files)
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

variable {T : LinkRoutes.Types} {ε G P R D L : Type}
  {r : Native T ε G P R D L} {fs : Files} {g : G} {pop : P}
  {a : R} {d : D} {x : T.Settings} {f : Front T} {tail : LinkRoutes.Calls T}

/-- For Bald.front i s this is Bald.front i with only s.command replaced.
In particular the parse and origin update inside eager are unchanged. -/
def projected (r : Native T ε G P R D L) (raw : G → Inputs T.Object) (f : Front T) : Front T :=
  { f with command := fun disk args =>
      (r.expand disk args).toOption.map fun group =>
        (r.settings group, (raw group).map Raw.path) }

/-- Invert the worker observation at the *given* successful expansion.
The second comparison identifies the population even when load is not
injective. No success or byte preservation premise on eager is needed. -/
theorem returned (intake : Intake r f fs x)
    (opened : r.expand fs argv = .ok g) (loaded : r.load g = .ok pop) :
    r.settings g = x ∧ expand f fs (r.settings g) paths = some (intake.raw g) ∧
      r.objects pop = (intake.raw g).map Raw.object := by
  have workers := intake.workers
  rw [opened,serialGroups] at workers
  obtain ⟨us,run,eq⟩ := Option.map_eq_some_iff.mp workers.symm
  have settings : x = r.settings g := congrArg Prod.fst eq
  have raw : us = intake.raw g := congrArg Prod.snd eq
  obtain ⟨p,ok,objects⟩ := intake.loaded g opened
  cases Except.ok.inj (ok.symm.trans loaded)
  exact ⟨settings.symm,by rw [← settings,← raw]; exact run,objects⟩

theorem commandOf (intake : Intake r f fs x)
    (opened : r.expand fs argv = .ok g) (loaded : r.load g = .ok pop) :
    (projected r intake.raw f).command fs argv = some (r.settings g,paths) := by
  obtain ⟨_,run,_⟩ := returned intake opened loaded
  have names : (intake.raw g).map Raw.path = paths := by
    obtain ⟨len,rows⟩ := expand_iff.mp run
    apply List.ext_getElem
    · rw [List.length_map,len]
    intro n _ h
    obtain ⟨b,u,_,_,row⟩ := rows n h
    rw [List.getElem_map, (List.getElem?_eq_some_iff.mp row).2]
  simp only [projected,opened,Except.toOption,Option.map_some,names]
  rfl

/-- Reduce the caller's Reads obligation to buffer preservation on the
two returned rows. No second expansion or parse-success proof is needed. -/
theorem readPair (intake : Intake r f fs x)
    (opened : r.expand fs argv = .ok g) (loaded : r.load g = .ok pop)
    (bytes : T.Object → ByteArray)
    (preserved : ∀ row ∈ intake.raw g, bytes row.object = row.bytes) :
    Reads (projected r intake.raw f) fs (r.settings g) bytes := by
  obtain ⟨_,run,_⟩ := returned intake opened loaded
  refine ⟨commandOf intake opened loaded,?_⟩
  intro n h b read
  obtain ⟨c,u,atDisk,ok,row⟩ := (expand_iff.mp run).2 n h
  cases Option.some.inj (atDisk.symm.trans read)
  exact ⟨u,ok,preserved _ (List.mem_iff_getElem?.mpr ⟨n,row⟩)⟩

/-- The program uses the actual pre-diagnostic binding and mask. -/
def selected (r : Native T ε G P R D L) (g : G) (pop : P) (a : R) : DriverProductionRoot.Program T :=
  ⟨r.settings g,r.objects pop,r.binding a,r.kept a⟩

variable {p : DriverProductionObserve.Prepared (calls f tail) (r.settings g) (r.objects pop)}

theorem inputs (intake : Intake r f fs x)
    (opened : r.expand fs argv = .ok g) (loaded : r.load g = .ok pop)
    (gates : Gates r pop p) (bound : r.bind pop = .ok a) :
    LinkRoutes.Stage.inputs (calls (projected r intake.raw f) tail) fs argv =
      some (selected r g pop a) := by
  obtain ⟨_,run,files⟩ := returned intake opened loaded
  let front := projected r intake.raw f
  have cmd := commandOf intake opened loaded
  have batch : expand front fs (r.settings g) paths = some (intake.raw g) := run
  have start := DriverProductionRoot.inputs front tail cmd batch p.off
  change LinkRoutes.Stage.inputs _ _ _ = _ at start
  have com : tail.comdat (r.settings g) (r.objects pop) = some p.dropped := p.comdat
  have gl : tail.globals (r.settings g) (r.objects pop) = some p.shards := p.globals
  have bind := gates.bind
  rw [bound] at bind
  change tail.bind (r.settings g) (r.objects pop) p.dropped
    (tail.winners (r.settings g) (r.objects pop) p.dropped p.shards) = some (r.binding a) at bind
  rw [start]
  erw [← files]
  simp only [com,gl,Option.bind_eq_bind,Option.bind,bind,Option.pure_def,selected,
    gates.kept a bound]
  rfl

/-- The eager field here is definitionally the one of DriverProductionRoot.Bald.front
with parse := s.parse and stamp := Bald.stamp s.origin. -/
def eagerFront (command : Files → List String → Option (T.Settings × List String))
    (parse : T.Settings → Nat → String → ByteArray → Option T.Object)
    (stamp : Nat → T.Object → T.Object) : Front T :=
  ⟨command,fun settings n path b => (parse settings n path b).map (stamp n)⟩

variable {command : Files → List String → Option (T.Settings × List String)}
  {parse : T.Settings → Nat → String → ByteArray → Option T.Object}
  {stamp : Nat → T.Object → T.Object}

/-- Identify both local returns and the complete raw vector. A reordered
load or a stamp using the other operand index cannot be substituted. -/
theorem stamped (reads : DriverScopeDisk.Reads fs .caller)
    (intake : Intake r (eagerFront command parse stamp) fs x)
    (opened : r.expand fs argv = .ok g) (loaded : r.load g = .ok pop) :
    ∃ u v, parse (r.settings g) 0 "a.o" first = some u ∧
      parse (r.settings g) 1 "b.o" LinkShared.second = some v ∧
      intake.raw g = [⟨"a.o",first,stamp 0 u⟩,⟨"b.o",LinkShared.second,stamp 1 v⟩] ∧
      r.objects pop = [stamp 0 u,stamp 1 v] := by
  obtain ⟨_,run,files⟩ := returned intake opened loaded
  obtain ⟨len,rows⟩ := expand_iff.mp run
  obtain ⟨b,w,left,one,row⟩ := rows 0 (by decide)
  obtain ⟨c,y,right,two,col⟩ := rows 1 (by decide)
  have hb : b = first := Option.some.inj (left.symm.trans reads.readA)
  have hc : c = LinkShared.second := Option.some.inj (right.symm.trans reads.readB)
  subst b c
  obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp one
  obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp two
  have raw : intake.raw g = [⟨"a.o",first,stamp 0 u⟩,⟨"b.o",LinkShared.second,stamp 1 v⟩] := by
    apply List.ext_getElem?
    rintro (_ | _ | n)
    · exact row
    · exact col
    · rw [List.getElem?_eq_none (by rw [len]; simp [paths])]
      rfl
  exact ⟨u,v,hu,hv,raw,by rw [files,raw]; rfl⟩

/-- Supply the last argument of Delivered.disk from the two caller reads.
The bound and diagnosed equations are projections of Delivered at the
same pack and store. The checked continuation can still return an error. -/
theorem disk (reads : DriverScopeDisk.Reads fs .caller)
    (intake : Intake r (eagerFront command parse stamp) fs x)
    (opened : r.expand fs argv = .ok g) (loaded : r.load g = .ok pop)
    {prep : DriverProductionObserve.Prepared (calls (eagerFront command parse stamp) tail) (r.settings g) (r.objects pop)}
    (delivery : DriverScopeDisk.Scope fs argv →
      Gates r pop prep ∧ r.run fs argv = r.checked d)
    (bound : r.bind pop = .ok a) (diagnosed : r.diagnose pop a = .ok d) :
    let front := projected r intake.raw (eagerFront command parse stamp)
    let y := selected r g pop a
    LinkRoutes.Stage.inputs (calls front tail) fs argv = some y ∧
      tail.undefined y.settings y.files y.binding y.live = some () ∧
      r.run fs argv = r.checked d ∧
      (intake.raw g).map Raw.bytes = PC.program.link.source.files.toList.map (·.bytes) ∧
      ∃ u v, parse y.settings 0 "a.o" first = some u ∧
        parse y.settings 1 "b.o" LinkShared.second = some v ∧
        y.files = [stamp 0 u,stamp 1 v] := by
  obtain ⟨gates,run⟩ := delivery ⟨rfl,.caller,reads⟩
  obtain ⟨u,v,one,two,raw,objects⟩ := stamped reads intake opened loaded
  refine ⟨inputs intake opened loaded gates bound,?_,run,?_,u,v,one,two,objects⟩
  · have ok := gates.diagnose a bound
    rw [diagnosed] at ok
    unfold selected
    rw [gates.kept a bound]
    exact ok
  · rw [raw,PC.selected,PC.one_is,LinkShared.Run.two_is]
    rfl

/-- The reference half of Chose for any interpretation covering this
scope under ld.bfd. The interpretation's knows field remains separate. -/
theorem linked {σ τ υ : Type} (m : Meanings σ τ υ)
    (inv : m.invocation = DriverGnuDomain.inv)
    (on : ∀ disk args, DriverScopeDisk.Scope disk args → m.on disk args)
    (reads : DriverScopeDisk.Reads fs .caller) :
    Linked m fs argv PC.program ∧ PC.program.allows [] = true := by
  have scope : DriverScopeDisk.Scope fs argv := ⟨rfl,.caller,reads⟩
  have ref := DriverScopeDisk.referenceCases scope
  rw [reads.kind] at ref
  refine ⟨⟨on _ _ scope,?_,?_⟩,rfl⟩
  · rw [inv]
    exact (DriverScopeDisk.original .caller).asks reads PC.bfd.1
  · rw [inv,ref]; rfl

#print axioms returned
#print axioms commandOf
#print axioms readPair
#print axioms inputs
#print axioms stamped
#print axioms disk
#print axioms linked
end LinkReference.Equivalence.DriverCallerSelection
