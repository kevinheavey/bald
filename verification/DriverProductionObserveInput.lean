import DriverProductionObserveFinish
import DriverProductionRootRows
import DriverInputScheduler
import DriverRouteFreshExecution

/-! The serial open_groups arm collects both results before propagating
an error. No Once cells, priority query or successful bind are needed. -/
namespace LinkReference.Equivalence.DriverProductionObserve
open CoreLink (Files)
open LinkRoutes (Calls Types)
open DriverProductionRoot
open DriverFreshExits (argv)

abbrev paths := ["a.o","b.o"]

variable {T : Types} {front : Front T} {tail : Calls T} {fs : Files}
  {x : T.Settings} {ε G P R D L : Type}

abbrev Native (T : Types) (ε G P R D L : Type) := Sites (between T).types ε G P R D L

/-- The order here is that of Vec<Result<_>> in bald-input::open_groups. -/
def groups (front : Front T) (fs : Files) (x : T.Settings) :=
  (List.finRange paths.length).map (worker front fs x paths)

theorem serialGroups :
    (groups front fs x).mapM id = expand front fs x paths := by
  unfold groups expand
  generalize List.finRange paths.length = is
  induction is with
  | nil => rfl
  | cons i is ih => simp [List.mapM_cons,ih]

theorem noPriority (sizes : DirectInputOrder.Index paths → Nat) :
    Scheduler.priority true sizes = [] := rfl

/-- The translated command and local eager worker equations. bytes is
the observation of the final object's input buffer, not its disk name. -/
structure Reads (front : Front T) (fs : Files) (x : T.Settings)
    (bytes : T.Object → ByteArray) : Prop where
  command : front.command fs argv = some (x,paths)
  eager : ∀ i (h : i < paths.length) b, fs.read paths[i] = some b →
    ∃ u, front.eager x i paths[i] b = some u ∧ bytes u = b

variable {bytes : T.Object → ByteArray} {r : Native T ε G P R D L}

/-- Values exposed on the native expanded batch. With no archive
members the loaded path must actually return the eager objects, in
order. This is the materializer obligation, not an identity by fiat. -/
structure Intake (r : Native T ε G P R D L) (front : Front T) (fs : Files)
    (x : T.Settings) where
  raw : G → Inputs T.Object
  run : r.run fs argv = (r.expand fs argv).bind r.expanded
  workers : (r.expand fs argv).toOption.map (fun g => (r.settings g,raw g)) =
    ((groups front fs x).mapM id).map (x,·)
  expanded : ∀ g, r.expand fs argv = .ok g →
    r.expanded g = (r.load g).bind r.finish
  loaded : ∀ g, r.expand fs argv = .ok g →
    ∃ pop, r.load g = .ok pop ∧ r.objects pop = (raw g).map Raw.object

theorem batch {a b} (reads : Reads front fs x bytes)
    (left : fs.read "a.o" = some a) (right : fs.read "b.o" = some b) :
    ∃ u v, bytes u = a ∧ bytes v = b ∧
      expand front fs x paths = some [⟨"a.o",a,u⟩,⟨"b.o",b,v⟩] := by
  obtain ⟨u,first,one⟩ := reads.eager 0 (by decide) a left
  obtain ⟨v,second,two⟩ := reads.eager 1 (by decide) b right
  refine ⟨u,v,one,two,expand_iff.mpr ⟨rfl,?_⟩⟩
  rintro (_ | _ | i) h
  · exact ⟨a,u,left,first,rfl⟩
  · exact ⟨b,v,right,second,rfl⟩
  · simp [paths] at h; omega

/-- All later observations are indexed by the native results of
expand and load. For the Aeneas front take T := inner.types σ,
front := DriverProductionRoot.Bald.front inner source, and
bytes := fun u => BaldStage.bytesOf u.file.data. -/
def Downstream (r : Native T ε G P R D L) (front : Front T) (tail : Calls T)
    (fs : Files) : Prop :=
  ∀ g, r.expand fs argv = .ok g → ∀ pop, r.load g = .ok pop →
    ∃ p : Prepared (calls front tail) (r.settings g) (r.objects pop),
      Gates r pop p ∧ ReachedOutput r pop p

/-- Retain the actual native result of materialization independently
of resolution. This also exposes the prefix needed by reach if the
layout and emission proofs have not yet been supplied. -/
theorem openedPair {a b} (tail : Calls T) (reads : Reads front fs x bytes)
    (left : fs.read "a.o" = some a) (right : fs.read "b.o" = some b)
    (intake : Intake r front fs x) :
    let c := calls front tail
    ∃ g pop u v s xs, Entry r fs argv g pop ∧ r.settings g = x ∧ r.objects pop = [u,v] ∧
      bytes u = a ∧ bytes v = b ∧
      LinkRoutes.Does c serial fs argv (LinkRoutes.start c)
        [.call .openInputs true,.call .select true,.call .parse true] s ∧
      s.command = some (r.settings g,xs) ∧ s.objects = some (r.objects pop) ∧ s.hints = c.first := by
  obtain ⟨u,v,one,two,made⟩ := batch reads left right
  have run := intake.workers
  rw [serialGroups,made] at run
  obtain ⟨g,opened,eq⟩ := Option.map_eq_some_iff.mp run
  have start : r.expand fs argv = .ok g := by
    cases h : r.expand fs argv <;> rw [h] at opened
    · cases opened
    · cases Option.some.inj opened; rfl
  obtain ⟨pop,loaded,same⟩ := intake.loaded g start
  have entry : Entry r fs argv g pop := ⟨intake.run,start,intake.expanded g start,loaded⟩
  have cmd := congrArg Prod.fst eq
  have objects : r.objects pop = [u,v] := same.trans (congrArg (List.map Raw.object) (congrArg Prod.snd eq))
  refine ⟨g,pop,u,v,_,intake.raw g,entry,cmd,objects,one,two,
    prefixRun tail serial reads.command made,?_,?_,rfl⟩
  · exact congrArg some eq.symm
  · rw [objects]; rfl

theorem fromReads {a b} (reads : Reads front fs x bytes)
    (left : fs.read "a.o" = some a) (right : fs.read "b.o" = some b)
    (intake : Intake r front fs x) (later : Downstream r front tail fs) :
    ∃ g pop u v, Entry r fs argv g pop ∧ r.settings g = x ∧ r.objects pop = [u,v] ∧
      bytes u = a ∧ bytes v = b ∧ Observed (calls front tail) fs argv r pop := by
  obtain ⟨g,pop,u,v,s,xs,entry,cmd,objects,one,two,steps,hc,ho,hh⟩ :=
    openedPair tail reads left right intake
  obtain ⟨p,gates,output⟩ := later g entry.opened pop entry.loaded
  exact ⟨g,pop,u,v,entry,cmd,objects,one,two,finish entry gates output steps hc ho hh⟩

#print axioms serialGroups
#print axioms noPriority
#print axioms batch
#print axioms openedPair
#print axioms fromReads
end LinkReference.Equivalence.DriverProductionObserve
