import DriverHeaderReturnPc

/-! The LOADs follow DriverPcWritable.Controls. Keep different sentinel
bytes in the earlier producer and the table result. -/
namespace DriverHeaderReturn.Controls
open DriverTypedHeader DriverHeaderTransport LinkRoutes

private def loads : List Segment :=
  [⟨4,0,0x400000,0x400000,288,288,1⟩,⟨5,4096,0x401000,0x401000,9,9,1⟩,
   ⟨6,8192,0x402000,0x402000,2,2,1⟩]

private def extra : Extra := ⟨0,0,0x401000,8200,0,5⟩
private def src : Source Nat Nat Segment Unit :=
  ⟨[0,1,2],[0,1,2],(),0,loads.reverse,0,0,0,4,0,false,false⟩
private def fields := DriverTypedHeader.result src true (some 0) loads
private def h := encodePc extra 62 4 4096 loads
private def old := DriverWriters.fill 289 0xAA
private def table := DriverWriters.fill 289 0xBB
private def written := (run () extra id fields table).toOption
private def replay := (project h 288 old).map (write table)

theorem live : Pc src loads id extra ∧ Joined src true (some (4096,loads)) fields := by
  refine ⟨?_,(joined_iff src true (last := loads) rfl fields).mpr rfl⟩
  constructor <;> decide

#guard written == replay
#guard written.any fun b =>
  b.size == 289 && b[0]! == 127 && b[25]! == 16 && b[56]! == 4 &&
  b[68]! == 4 && b[124]! == 5 && b[180]! == 6 && b[232]! == 0x51 &&
  b[236]! == 6 && b[280]! == 16 && b[287]! == 0 && b[288]! == 0xBB
#guard written != (run () extra id {fields with segments := src.segments} table).toOption
#guard written != (run () extra id fields old).toOption
#guard (run () extra id {fields with phnum := 3} table).toOption.isNone
#guard (run () extra id fields (zeros 287)).toOption.isNone
#guard (run () extra id fields (zeros 288)).toOption.isSome
#guard (project h 288 (zeros 287)).isNone
#guard (run () {extra with shoff := 0} id fields table).toOption.isNone

#print axioms live
end DriverHeaderReturn.Controls
