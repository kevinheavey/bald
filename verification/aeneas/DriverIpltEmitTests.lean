import DriverIpltEmitSlice
import StubReachCases

/-! Two adjacent stubs with a nonzero file offset and an intervening word store. -/
open Aeneas Aeneas.Std DriverIpltEmit StubReachCases
namespace DriverIpltEmitTests

def image (ibt : Bool) (code words : Std.U64) : List Nat :=
  let a : Areas := ⟨{ area code 32#u64 with offset := 2#u64 },area words 16#u64,ibt⟩
  emit a (fun i => [(34+i*8,List.replicate 8 (i+1))]) (List.replicate 50 0) 2

def plain := image false 0x1000#u64 0x3000#u64
def landing := image true 0x3000#u64 0x1000#u64

#guard plain.take 8 == [0,0,255,37,250,31,0,0]
#guard (plain.drop 18).take 6 == [255,37,242,31,0,0]
#guard (landing.drop 2).take 10 == [243,15,30,250,255,37,246,223,255,255]
#guard (landing.drop 18).take 10 == [243,15,30,250,255,37,238,223,255,255]
#guard landing.drop 34 == List.replicate 8 1 ++ List.replicate 8 2

def copied (checked ibt : Bool) (code words : Std.U64) : List Nat :=
  let a : Areas := ⟨{ area code 32#u64 with offset := 2#u64 },area words 16#u64,ibt⟩
  let out := Slice.from (List.replicate 34 0#u8) (by scalar_tac)
  match (rounds checked a (fun _ s => Result.ok s) out 2).match with
  | .ok t => view t
  | _ => []

#guard copied true false 0x1000#u64 0x3000#u64 == plain.take 34
#guard copied false true 0x3000#u64 0x1000#u64 == landing.take 34

end DriverIpltEmitTests
