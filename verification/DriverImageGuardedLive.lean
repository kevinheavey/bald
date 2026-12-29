import DriverPositiveExampleInput
import DriverRouteEvidenceArgs
import LinkReferenceDriver

/-! Run with lean --run on Bald's out in the directory containing the
stripped pilot's a.o and b.o. Check protection again after replacing the
stack header with a RELRO interval covering the native data placement. -/
open LinkReference LinkReference.Equivalence SystemLink.Meaning Relr.Elf

private def put64 (b : ByteArray) (p x : Nat) : ByteArray :=
  (List.range 8).foldl (fun a i => a.set! (p+i) (x / 256^i).toUInt8) b

private def checkGuard (selection : Selection) (w : SystemLink.Meaning.Places)
    (b : ByteArray) : IO Bool := do
  let f ← IO.ofExcept (File.open b w.startup)
  let audit : Case := ⟨selection.grown [],w,f⟩
  return audit.guarded

def main : IO Unit := do
  unless (← IO.FS.readBinFile "a.o").data == DriverPositiveExample.PC.first.data &&
      (← IO.FS.readBinFile "b.o").data == LinkShared.second.data do
    throw (IO.userError "unexpected pilot inputs")
  let state ← Invocation.interpret (.driver "ld.bfd") DriverRouteEvidence.Witness.args
  let selection ← LinkReference.System.program state.job
  let b ← IO.FS.readBinFile "out"
  let [ro,rx,rw,stack] := loads b | throw (IO.userError "expected four rows")
  unless [ro,rx,rw].all (·.segment.kind == 1) && [ro.flags,rx.flags,rw.flags] == [4,5,6] &&
      stack.segment.kind == 0x6474e551 && number b 32 8 == 64 && number b 54 2 == 56 do
    throw (IO.userError "unexpected GNU program headers")
  let t := rx.segment.vaddr
  let d := rw.segment.vaddr
  unless rw.segment.filesz == 2 && number b rw.segment.offset 2 == 0x0605 do
    throw (IO.userError "expected both stored data bytes")
  let w : SystemLink.Meaning.Places := {
    base := .ofList [((0,1),t),((1,1),t+8),((0,3),d),((1,2),d+1)]
    startup := some (0,0) }
  let p := 64+3*56
  let damaged := put64 (put64 (b.set! p 0x52) (p+16) d) (p+40) 4096
  unless (← checkGuard selection w b) && !(← checkGuard selection w damaged) do
    throw (IO.userError "expected only the RELRO overwrite to fail protection")
  IO.println s!"guarded at data VA {d}, rejected RELRO overwrite"
