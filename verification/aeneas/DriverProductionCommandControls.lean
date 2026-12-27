import DriverProductionCommandOpen
import DriverProductionCommandScript
import CommandDriver
import DriverGnuDomainExamples

/-! Repeated operands are distinct occurrences. Exercise both forms of
the prefix on the caller alone, without a provider of f. -/
namespace LinkReference.Equivalence.DriverProductionCommand
open Aeneas Aeneas.Std
open DriverGnuDomain DriverPositiveExample.PC

theorem repeated (strip : Bool) : Domain files (argv strip ["a.o","a.o"]) := by
  have one := operands callerOnly "a.o" List.mem_cons_self
  refine ⟨strip,["a.o","a.o"],rfl,by decide,by decide,?_⟩
  intro p m
  have : p = "a.o" := by simpa using m
  exact this.symm ▸ one

theorem callerFits : CommandFiles.Fits {read := fun p => if p = "a.o" then some first else none} := by
  have small := (operands callerOnly "a.o" List.mem_cons_self).openFile
  obtain ⟨b,size,_,eq,_⟩ := small
  have same : first = b := Option.some.inj eq
  have bound : first.size ≤ 1048576 := same.symm ▸ size
  constructor
  · intro p b read
    change (if p = "a.o" then some first else none) = some b at read
    split at read
    · rename_i e
      cases read
      subst p
      exact ⟨by decide +kernel,by scalar_tac⟩
    · cases read
  · intro p src read _
    change (if p = "a.o" then some first else none) = some src.toByteArray at read
    split at read
    · rw [Option.some.inj read] at bound
      exact bound
    · cases read

theorem twice :
    ∃ d : CommandClaim.Driver Unit, ∀ strip : Bool,
      let disk : CoreLink.Files := {read := fun p => if p = "a.o" then some first else none}
      CommandClaim.arguments d disk (argv strip ["a.o","a.o"]) =
        some (projected strip ["a.o","a.o"],[.leaf ⟨"a.o",false,first⟩,.leaf ⟨"a.o",false,first⟩]) ∧
      ∃ x, CommandAsked.read d disk (argv strip ["a.o","a.o"]) = some x ∧ Policy x := by
  obtain ⟨d⟩ := CommandDriver.driver_possible
  refine ⟨d,fun strip => ?_⟩
  let disk : CoreLink.Files := {read := fun p => if p = "a.o" then some first else none}
  have h : Domain disk (argv strip ["a.o","a.o"]) := by
    refine ⟨strip,["a.o","a.o"],rfl,by decide,by decide,?_⟩
    intro p hp
    have : p = "a.o" := by simpa using hp
    subst p
    exact ⟨by decide +kernel,by decide +kernel,rfl,first,by simp [disk],caller⟩
  obtain ⟨_,_,_,seen,ok,_⟩ := read d h
  exact ⟨arguments d callerFits h,_,seen,ok⟩

theorem stripChanges (paths : List String) :
    (projected true paths).finish.strip = .all ∧ (projected false paths).finish.strip = .nothing ∧
    (projected true paths).finish.buildId = none ∧ (projected false paths).finish.buildId = none :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem rejectsChanges {x : SystemLink.Stages.Settings} (h : Policy x) :
    ¬ Policy {x with multiple := true} ∧ ¬ Policy {x with checksObjects := false} ∧
    ¬ Policy {x with gc := true} ∧ ¬ Policy {x with buildId := some 20} ∧
    x.checksObjects = true :=
  ⟨fun k => Bool.noConfusion k.duplicates,fun k => Bool.noConfusion k.objects,
    fun k => Bool.noConfusion k.gc,(fun k => by cases k.buildId),h.objects⟩

#print axioms repeated
#print axioms callerFits
#print axioms twice
#print axioms stripChanges
#print axioms rejectsChanges
end LinkReference.Equivalence.DriverProductionCommand
