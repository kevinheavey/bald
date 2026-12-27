import DriverSelectedCall
import DriverSelectedCallMutation
import DriverGnuDomainExamples

namespace LinkReference.Equivalence.DriverSelectedCall.Controls
open Aeneas Aeneas.Std Result
open DriverGnuDomain DriverCommandInit
open DriverDriverEmulation (bfd pcSelection)
open bald_args_types.bald_args_pe_gnu (ParserDriver)
open DriverPositiveExample.PC (files first)

local instance : bald_args_types.Foreign Unit where
  function0 _ := fail .panic
  function1 _ _ := fail .panic
  function2 _ := fail .panic
  function3 _ _ := fail .panic
  function4 _ _ := fail .panic

private theorem objects (strip : Bool) : Domain files (argv strip ["a.o","b.o"]) := by
  refine ⟨strip,["a.o","b.o"],rfl,by decide,by decide,?_⟩
  intro p hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl
  · exact ⟨by decide +kernel,by decide +kernel,rfl,first,by kernel_rfl,caller⟩
  · exact ⟨by decide +kernel,by decide +kernel,rfl,LinkShared.second,by kernel_rfl,callee⟩

/-- Both strip settings have an actual selection and a reached call.
Change only the program or only the environment on that very slice. -/
theorem witness (strip : Bool) :
    ∃ (line : Slice Str) (r : Reached Nat Nat),
      List.Forall₂ CommandWords.Text line.val (argv strip ["a.o","b.o"]) ∧
      ParserDriver.select (some bfd) line false none = ok .Gnu ∧
      ParserDriver.select (some DriverDriverSelect.lld.val) line false none ≠ ok .Gnu ∧
      ParserDriver.select (some bfd) line false (some (toStr "i386pe")) = ok (.GnuPe .I386) ∧
      parse_with_diagnostics_inner (gnu 7 plain (some 12) none .inputs
        (argv strip ["a.o","b.o"])) = some r ∧
      r.call.native = plain ∧ r.call.errors = (7,[]) ∧ r.call.rejected = some 12 ∧
      r.call.input = (argv strip ["a.o","b.o"], .options, some "ld.bfd") := by
  obtain ⟨line,words,run,pe⟩ := pcSelection strip
  obtain ⟨chosen,_,_,_,_,r,_,rfl,_,_,_,hit,errors,_,native,_,_,_,rej,input,_⟩ :=
    selectedCall strip (7 : Nat) (some (12 : Nat)) plain plain_fields.1 (objects strip) words
  exact ⟨line,r,text.mp words,run,changedProgram line,pe,hit,native,errors,rej,input⟩

#print axioms witness
end LinkReference.Equivalence.DriverSelectedCall.Controls
