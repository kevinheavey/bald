import DriverGuardBound

/-! Nonvacuity on all three raw snapshots and on a different command at
the occurrence bound. Use a cache decoder and probes willing to accept. -/
namespace LinkReference.Equivalence.DriverGuardBound
open CoreLink (Files)
open DriverGnuDomain DriverUnifiedScope DriverPositiveExample
open DriverFreshExits (branch incremental request)
open DriverFreshExits.Cases (cold)
open DriverRouteFresh (risk clear)
open DriverRouteEvidence (next)
open DriverRouteEvidence.Witness (args j1)
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

private theorem pairRaw {a : ByteArray} (reg : regular a = true) (ok : directory a = true) :
    Raw (pairFiles a) ["a.o","b.o"] := by
  refine ⟨pair reg,?_⟩
  intro p mem b read
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · exact (Option.some.inj (show some a = some b from read)) ▸ ok
  · exact (Option.some.inj (show some LinkShared.second = some b from read)) ▸ directories.2.1

theorem unified {fs : Files} {xs : List String} (h : Scope fs xs) :
    xs = argv true ["a.o","b.o"] ∧ Raw fs ["a.o","b.o"] ∧ Cold fs cold := by
  rcases (casesOf _ _).mp h with ⟨rfl,rfl | rfl | rfl⟩
  · exact ⟨rfl,pairRaw caller directories.1,⟨rfl,rfl⟩⟩
  · exact ⟨rfl,pairRaw callee directories.2.1,⟨rfl,rfl⟩⟩
  · exact ⟨rfl,pairRaw MissingPair.regularFirst directories.2.2,⟨rfl,rfl⟩⟩

theorem snapshots (k : InputKind) :
    let fs := snapshot k
    let d := checks fs ["a.o","b.o"] (some "script") (some "sections")
    HandsFor inv fs args j1 ∧
    (∀ pool, branch fs cold j1 pool = .proceed false) ∧
    risk j1 d (targets fs ["a.o","b.o"]) = clear ∧
    ∃ o : SystemLink.Options, o.static = true ∧ o.machine = .x86 ∧ o.script = none ∧
      next (DriverRouteFresh.layout j1 o d) = .settled := by
  obtain ⟨_,raw,fresh⟩ := unified (DriverUnifiedScope.inhabited k)
  obtain ⟨hand,_,go,safe,_,o,_,_,_,static,x86,no,_,done⟩ :=
    bound raw fresh (some "script") (some "sections")
  rw [show j1 = command ["a.o","b.o"] by kernel_rfl]
  exact ⟨hand,go,safe,o,static,x86,no,done⟩

def many : Files where
  read p := if p = "unit_1.o" then some PC.first else none

theorem repeated (n : Nat) (pos : 0 < n) (few : n ≤ 64) :
    Raw many (List.replicate n "unit_1.o") ∧ Cold many cold := by
  refine ⟨⟨⟨true,_,rfl,?_,by simpa using few,?_⟩,?_⟩,⟨rfl,rfl⟩⟩
  · simp [Nat.ne_of_gt pos]
  · intro p hp
    rw [List.eq_of_mem_replicate hp]
    exact ⟨by decide +kernel,by decide +kernel,rfl,PC.first,rfl,caller⟩
  · intro p hp b read
    rw [List.eq_of_mem_replicate hp] at read
    exact (Option.some.inj (show some PC.first = some b from read)) ▸ directories.1

theorem beyondPair :
    let ps := List.replicate 64 "unit_1.o"
    ¬ Scope many (argv true ps) ∧
    (∀ pool, branch many cold (command ps) pool = .proceed false) ∧
    rows many ps = List.replicate 64 [2] := by
  obtain ⟨raw,fresh⟩ := repeated 64 (by decide) (by decide)
  refine ⟨fun h => absurd h.1 (by decide +kernel),(exits raw fresh).1,?_⟩
  rw [rows,List.map_replicate]
  exact congrArg (List.replicate 64) snapshotCodes.1

/-- Neither just an absent output nor just a cold cache suffices when
the eligibility and probe results are unconstrained. -/
theorem controls :
    many.read "out" = none ∧
    branch many {cold with cache := some "unit_1.o"} (command ["unit_1.o"]) .post =
      .leave .repair ∧
    incremental (DriverStripParity.state false ["unit_1.o"]).job
      (request (argv false ["unit_1.o"])) cold.eligible = true := by
  exact ⟨rfl,rfl,rfl⟩

#print axioms unified
#print axioms snapshots
#print axioms beyondPair
#print axioms controls
end LinkReference.Equivalence.DriverGuardBound
