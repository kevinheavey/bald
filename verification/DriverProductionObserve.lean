import DriverProductionObserveScope

/-! Execution interface for a fresh, single-worker ld.bfd invocation.
Use one native caller, one eager front and one tail for all the disks.
The equations concern native operations on their reached inputs. No
caller result is computed by the reference, the table, or Stage.link.

The component proofs still have to instantiate the interface. In
particular DriverPaths checks word coverage, not the call-site equations
in Intake, Gates and Output. This result ends at the in-memory image. -/
namespace LinkReference.Equivalence.DriverProductionObserve
open CoreLink (Files)
open LinkRoutes (Types Calls)
open DriverProductionRoot (Front between calls)
open DriverFreshExits (argv driver)
open DriverUnifiedScope (Scope)

variable {T : Types} {ε G P R D L : Type} {r : Native T ε G P R D L}
  {front : Front T} {tail : Calls T} {bytes : T.Object → ByteArray}
  {fs : Files} {xs : List String}

/-- Only forget the error at the external Linker boundary. -/
def linker (r : Native T ε G P R D L) : Linker :=
  fun disk words => (r.run disk words).toOption

/-- The auxiliary cache path may not name either input. There are
no other readable files on the three snapshots. -/
theorem cacheMiss (h : Scope fs argv) (s : DriverFreshExits.State)
    (apart : ∀ p, s.cache = some p → p ∉ paths) : s.cache.bind fs.read = none := by
  obtain ⟨_,a,_,rfl⟩ := h
  cases e : s.cache with
  | none => rfl
  | some p =>
    have no := apart p e
    simp [paths] at no
    simp [DriverUnifiedScope.pairFiles,no.1,no.2]

/-- The first worker can supply Reads through Bald.front's parse and
stamp. Intake belongs to the caller of open_groups and prepare_loaded.
The remaining proofs are needed only at the returned population. -/
structure Components (r : Native T ε G P R D L) (front : Front T) (tail : Calls T)
    (bytes : T.Object → ByteArray) (fs : Files) where
  x : T.Settings
  reads : Reads front fs x bytes
  intake : Intake r front fs x
  later : Downstream r front tail fs

/-- Stronger than the existential route in DrivesFor. Both the native
population and the exact source of a refusal survive. The two reads are
kept even on a duplicate. There is no MeantFor or successful reference
selection premise. -/
theorem production_observed (h : Scope fs xs) (localCalls : Components r front tail bytes fs) :
    ∃ g pop u v, Entry r fs xs g pop ∧ r.settings g = localCalls.x ∧
      r.objects pop = [u,v] ∧ fs.read "a.o" = some (bytes u) ∧
      fs.read "b.o" = some (bytes v) ∧ Observed (calls front tail) fs xs r pop := by
  have words : xs = argv := h.1
  subst xs
  obtain ⟨⟨a,left,_⟩,right,_⟩ := operands h
  obtain ⟨g,pop,u,v,entry,cmd,objs,first,second,run⟩ :=
    fromReads localCalls.reads left right localCalls.intake localCalls.later
  exact ⟨g,pop,u,v,entry,cmd,objs,by rw [first,left],by rw [second,right],run⟩

/-- Produce the exact interface consumed by DriverStages. All traces
are clean, including a bind error without an AsksSystemFor witness.
No Faithful.apart obligation is introduced on either refusal. -/
theorem drives (s : DriverFreshExits.State) (apart : ∀ p, s.cache = some p → p ∉ paths)
    (components : ∀ disk, Scope disk argv →
      DriverFreshExits.branch disk s DriverRouteEvidence.Witness.j1 .caller = .proceed false →
      Nonempty (Components r front tail bytes disk)) :
    LinkRoutes.Threads serial ∧
      DrivesFor (i := between T) (calls front tail) driver serial Scope (linker r) := by
  refine ⟨JoinWitness.in_order,?_⟩
  intro disk words here _
  have eq : words = argv := here.1
  subst words
  have loaded := (fresh here s (cacheMiss here s apart)).2 .caller
  obtain ⟨component⟩ := components disk here loaded
  obtain ⟨_,_,_,_,_,_,_,_,_,ok,events,t,valid,run,clean,result,_⟩ :=
    production_observed here component
  exact ⟨ok,events,t,valid,run,fun _ => clean,result⟩

#print axioms cacheMiss
#print axioms production_observed
#print axioms drives
end LinkReference.Equivalence.DriverProductionObserve
