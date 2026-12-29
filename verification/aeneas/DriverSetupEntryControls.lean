import DriverSetupEntryGroups

/-! Keep a hostile fallback. Unsupported paths must still reach it. -/
namespace LinkReference.Equivalence.DriverSetupEntry
open DriverDriveSites (Aux leaves callFull)
open DriverFreshExits (argv)
open DriverProductionObserve (Native)
open DriverUnifiedScope (snapshot InputKind)

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

private def reject : Aux Nat Unit :=
  ⟨fun _ _ => .error 1,fun _ => .error 2,fun _ => .error 3,fun _ => true,id⟩

private def io : DriverDriveSetup.Output Nat Unit Unit Unit :=
  ⟨id,fun _ _ _ _ _ _ => .error 4⟩

private def raw : View Nat Nat String Unit Unit :=
  ⟨7,8,none,none,[],[0,1],["a.o","b.o"],1024,some (),(),some "cache"⟩

private def test (x : View Nat Nat String Unit Unit) (k : InputKind) :=
  aux io () none reject (fun _ => x) (snapshot k)

private theorem installed (x : View Nat Nat String Unit Unit) (k : InputKind) :
    test x k = DriverDriveImplicit.install (DriverDriveSetup.install io () false none reject)
      (frame () none (fun _ => x)) := by
  have absent : (snapshot k).read "out" = none := by cases k <;> rfl
  simp only [test,aux,absent,Option.map_none,DriverDriveSetup.fresh]

theorem freshDisks (k : InputKind) :
    (test raw k).setup (snapshot k) argv = .ok () ∧
    (test raw k).implicitArgs () = .ok () := by
  have absent : (snapshot k).read "out" = none := by cases k <;> rfl
  exact (beforeMember io () none reject (fun _ => raw) (g := ()) absent rfl rfl rfl).2.2

theorem wrongWords (k : InputKind) :
    (test raw k).setup (snapshot k) (DriverGnuDomain.argv false DriverProductionObserve.paths) =
      .error 1 := by
  have diff : DriverGnuDomain.argv false DriverProductionObserve.paths ≠ argv := by decide
  simp only [installed,DriverDriveImplicit.install,DriverDriveSetup.install,ite_eq_right diff]
  rfl

theorem script (k : InputKind) : (test {raw with scripts := [()]} k).implicitArgs () = .error 2 := by
  rw [installed]
  rfl

theorem order (k : InputKind) : (test {raw with cliOrder := some ()} k).implicitArgs () = .error 2 := by
  rw [installed]
  rfl

/-- Passing the two upstream sites cannot turn a member error into a
successful return, even with an arbitrary native population and finish. -/
theorem memberFailure {T : LinkRoutes.Types} {P R D L : Type}
    (r : Native T Nat Unit P R D L) (k : InputKind)
    (opened : r.expand (snapshot k) argv = .ok ()) :
    callFull (leaves r (test raw k) (snapshot k) argv) = some (.dropped 3) := by
  let l := leaves r (test raw k) (snapshot k) argv
  have ready : l.setup = .ok () := (freshDisks k).1
  have start : l.inputs = .ok () := opened
  have passed : l.implicitArgs () = .ok () := (freshDisks k).2
  have bad : l.member () = .error 3 := by
    change (test raw k).member () = _
    rw [installed]
    rfl
  change callFull l = _
  simp only [DriverDriveSites.fullResult,ready,start,passed,bad]

theorem unsupported :
    collect [true] [] [Group.script (U := Nat)] = none ∧
    collect [true] [()] [.one 1 (some 0)] = none ∧
    collect [false] [] [.one 1 (some 0)] = none ∧
    collect [true] [] [.one 1 none] = none ∧
    collect [true] [] [.one 1 (some 1)] = none := by
  simp [collect,guard,registryOK,push]

/-- Redirect push from the units vector to the script vector. Preserve
the payload, callee, number of operands and all control-flow edges. -/
private def redirected := Control_bald_input_expansion_group.data_fn_push.withRow 1
  [⟨"_4",.use (.move "(_1 as variant bald_input_expansion_group::RawGroup::One)._0" .other)⟩,
    ⟨"_5",.other "&two-phase-mut (*_3)"⟩,⟨"_6",.use (.move "_4" .other)⟩,
    ⟨"_0",.call "alloc::vec::{alloc::vec::Vec<T>}::push"
      [.move "_5" .other,.move "_6" .other]⟩]

theorem mutations : pushing redirected = false ∧
    finishing (Control_bald_input.data_fn_mode.withRow 141 []) = false := by decide +kernel

#print axioms unsupported
#print axioms mutations
#print axioms freshDisks
#print axioms wrongWords
#print axioms script
#print axioms order
#print axioms memberFailure
end LinkReference.Equivalence.DriverSetupEntry
