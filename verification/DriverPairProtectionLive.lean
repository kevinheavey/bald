import DriverPositiveExampleCommand
import LinkReferenceDriver

/-! Run in a private directory with the Bald executable named ld.bfd.
Keep both LOAD membership and table size unchanged in each mutation. -/
open LinkReference LinkReference.Equivalence SystemLink.Meaning Relr.Elf

private def audit (selection : Selection) (places : SystemLink.Meaning.Places)
    (b : ByteArray) : IO (Bool × Bool) := do
  let file ← IO.ofExcept (File.open b places.startup)
  let c : Case := ⟨selection.grown [],places,file⟩
  return (c.featured,c.guarded)

private def word (b : ByteArray) (p x : Nat) : ByteArray :=
  (List.range 8).foldl (fun a i => a.set! (p+i) (x / 256^i).toUInt8) b

def main : IO Unit := do
  IO.FS.writeBinFile "a.o" DriverPositiveExample.PC.first
  IO.FS.writeBinFile "b.o" LinkShared.second
  let args := DriverRouteEvidence.Witness.args
  let state ← Invocation.interpret (.driver "ld.bfd") args
  let selection ← LinkReference.System.program state.job
  let _ ← IO.Process.run {cmd := "./ld.bfd", args := args.toArray}
  let b ← IO.FS.readBinFile "out"
  let [ro,rx,rw,stack] := loads b | throw (IO.userError "expected four rows")
  unless [ro,rx,rw].all (·.segment.kind == 1) && [ro.flags,rx.flags,rw.flags] == [4,5,6] &&
      stack.segment.kind == 0x6474e551 && stack.flags == 6 &&
      number b 32 8 == 64 && number b 54 2 == 56 do
    throw (IO.userError "unexpected ld.bfd rows")
  let t := rx.segment.vaddr
  let d := rw.segment.vaddr
  let places : SystemLink.Meaning.Places := {
    base := .ofList [((0,1),t),((1,1),t+8),((0,3),d),((1,2),d+1)]
    startup := some (0,0) }
  let p := 64+3*56
  let relro := word (word (b.set! p 0x52) (p+16) d) (p+40) 4096
  for (image,expected) in [(b,(true,true)),(relro,(true,false)),(b.set! p 0x53,(false,true))] do
    let result ← audit selection places image
    unless result == expected do
      throw (IO.userError s!"expected {expected}, got {result}")
    IO.println s!"tag {number image p 4}, featured {result.1}, guarded {result.2}"
