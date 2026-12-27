import DriverReadJoinChecks
import DriverReadJoinGNU
import DriverUnifiedScope

/-! Exercise each raw snapshot before binding can distinguish the successful,
duplicate-definition and missing-definition commands. -/
open Aeneas Aeneas.Std bald_input_parse
namespace LinkReference.Equivalence.DriverReadJoin
open DriverGnuDomain DriverPositiveExample DriverUnifiedScope
open DriverProductionCarry (Kept keep)
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem caller : check PC.first = true := by decide +kernel
theorem renamed : check MissingPair.first = true := by decide +kernel

private theorem pairReady {b : ByteArray} (good : check b = true) :
    Ready (pairFiles b) ["a.o","b.o"] := by
  intro n h
  match n with
  | 0 =>
    obtain ⟨f,ok⟩ := checked (path := "a.o") (by rw [Std.U32.max_eq]; decide +kernel) good
    exact ⟨b,f,rfl,ok⟩
  | 1 =>
    obtain ⟨f,ok⟩ := checked (path := "b.o") (by rw [Std.U32.max_eq]; decide +kernel) callee
    exact ⟨LinkShared.second,f,rfl,ok⟩
  | n+2 => simp at h

theorem ready (k : InputKind) : Ready (snapshot k) ["a.o","b.o"] := by
  cases k
  · exact pairReady caller
  · exact pairReady callee
  · exact pairReady renamed

#print axioms caller
#print axioms renamed
#print axioms ready
end LinkReference.Equivalence.DriverReadJoin
