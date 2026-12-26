import DriverGnuDomain
import DriverPositiveExampleInput
import DriverRouteEvidenceArgs

namespace LinkReference.Equivalence.DriverGnuDomain
open CoreLink DriverPositiveExample
open DriverRouteEvidence.Witness (args)
open LinkShared (second)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000

theorem caller : regular PC.first = true := by
  rw [← PC.one_is]
  decide_cbv

theorem callee : regular second = true := by
  rw [← LinkShared.Run.two_is]
  decide_cbv

theorem pair {a : ByteArray} (ha : regular a = true) :
    Domain {read := fun p => if p = "a.o" then some a else
      if p = "b.o" then some second else none} args := by
  refine ⟨true,["a.o","b.o"],rfl,by decide,by decide,?_⟩
  intro p hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl
  · exact ⟨by decide +kernel,by decide +kernel,rfl,a,by simp,ha⟩
  · exact ⟨by decide +kernel,by decide +kernel,rfl,second,by simp,callee⟩

theorem pc : Domain PC.files args := pair caller

/-- Leaving out the provider is allowed by the raw predicate. -/
theorem callerOnly : Domain PC.files (argv false ["a.o"]) := by
  refine ⟨false,["a.o"],rfl,by decide,by decide,?_⟩
  intro p hp
  obtain rfl := List.mem_singleton.mp hp
  exact ⟨by decide +kernel,by decide +kernel,rfl,PC.first,by kernel_rfl,caller⟩

theorem inhabited : ∃ files args, Domain files args := ⟨_,_,pc⟩

theorem noResponse (files : Files) : ¬ Domain files (argv true ["@a.o"]) := by
  intro h
  have bad := responseFree h "@a.o" (by simp [argv])
  exact absurd bad (by decide +kernel)

theorem noShared (files : Files) (rest : List String) : ¬ Domain files ("-shared" :: rest) := by
  rintro ⟨s,ps,e,_⟩
  have : "-shared" = "-static" := (List.cons.inj e).1
  contradiction

theorem tooMany (files : Files) : ¬ Domain files (argv true (List.replicate 65 "a.o")) := by
  intro h
  have := bounded h
  simp [argv] at this

-- Keep the rest of the caller intact while changing e_type or e_machine.
example : regular (PC.first.set! 16 3) = false ∧ regular (PC.first.set! 18 183) = false := by
  decide +kernel

example : path "-lfoo.o" = false ∧ path "x/y.o" = false ∧
    regular ByteArray.empty = false := by decide +kernel

#print axioms pc
#print axioms callerOnly
end LinkReference.Equivalence.DriverGnuDomain
