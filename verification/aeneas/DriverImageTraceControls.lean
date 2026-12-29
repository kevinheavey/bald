import DriverImageTrace

/-! Exercise both tags independently on a successful return. The mutable
page call changes the order and the first LOAD has a wider alignment. -/
namespace LinkReference.Equivalence.DriverImageTrace.Controls
open DriverHeaderReturn DriverHeaderTransport DriverTypedHeader Relr.Elf

private def last : List Segment :=
  [⟨4,0,0x400000,0x500000,288,288,8192⟩,⟨5,4096,0x401000,0x501000,9,9,1⟩,
    ⟨6,8192,0x402000,0x502000,2,2,1⟩]

private def src : DriverTypedHeader.Source Nat Nat Segment Unit :=
  ⟨[],[],(),0,last.reverse,0,0,0,4,0,false,false⟩
private def x := DriverTypedHeader.result src true (some 0) last
private def e : Extra := ⟨0,0,0x401000,8200,0,5⟩
private def buffer := DriverWriters.fill 289 0xaa
private def out := (run () e id x buffer).toOption.getD .empty

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem live : Returned out last := by
  have j : Joined src true (some (4096,last)) x :=
    (joined_iff src true (last := last) rfl x).mpr rfl
  have ok : run () e id x buffer = .ok out := by kernel_rfl
  simpa using returned (last := last) rfl j ok

#guard number out 88 8 == 0x500000 && number out 112 8 == 8192 && out[288]! == 0xaa
#guard (run () e id {x with stackExec := true} buffer).toOption.isNone
#guard (run () e id {x with spare := 1} buffer).toOption.isNone
#guard (run () e id {x with phnum := 3} buffer).toOption.isNone

theorem damaged :
    DriverTraceOwes.noHeader (out.set! 232 0x54) = false ∧
    ¬ DriverNoInterpreter.NoInterp (out.set! 120 3) := by
  refine ⟨by kernel_rfl,fun h => h 1 ?_ ?_⟩
  · decide +kernel
  · kernel_rfl

#print axioms live
#print axioms damaged
end LinkReference.Equivalence.DriverImageTrace.Controls
