import DriverImageStepped
import SystemLink

/-! Run with `lean --run DriverImageSteppedTests.lean a.o b.o out` on
the pilot linked as `ld.bfd -static -s -z noexecstack -o out a.o b.o`.
Only select the inputs. No reference address assignment or image build. -/
namespace LinkReference.Equivalence.DriverImageStepped.Tests
open SystemLink SystemLink.Meaning Relr.Elf

/-- Changing the alignment cannot be hidden by an unrelated placement
or extra sections when the nonempty LOAD is still readable. -/
theorem subpage {b : ByteArray} {f : File} {w : Places}
    (opened : File.open b w.startup = .ok f)
    {s : Relr.Mapping.Segment} {flags : Nat}
    (mem : (s,flags,2048) ∈ DriverLoadAlign.rows b)
    (load : s.kind = 1) (size : s.memsz ≠ 0) (p : Selection) :
    (Case.mk p w f).stepped = false := by
  apply Bool.eq_false_iff.mpr
  intro good
  rw [Case.stepped,List.all_eq_true] at good
  have row := good (s,flags,2048) (by
    change _ ∈ f.view.access
    rwa [(DriverLoadAlign.opened opened).1])
  simp [load,size] at row

private def inspect (p : Selection) (b : ByteArray) : Result Bool := do
  let w : Places := {startup := some (0,0)}
  let f ← File.open b w.startup
  return (Case.mk p w f).stepped

def replay (a b out : ByteArray) : Result Unit := do
  let inputs : List Input := [.object (← ObjectFile.read "a.o" a),.object (← ObjectFile.read "b.o" b)]
  let (fate,index) ← settleNames {fixed := true, output := "out"} inputs
  let (chosen,atoms) ← trim inputs fate index
  let p : Selection := ⟨chosen.options,chosen.link,atoms.toArray,.ofList [0,1],[]⟩
  require (number out 16 2 == 2 && number out 18 2 == 62 && Stripped.bounded out &&
    (Tls.Audit.headerRows out).isEmpty) "expected static x86-64 pilot headers"
  require (← inspect p out) "native output failed stepping"
  let some i := (List.range (number out 56 2)).find? fun i =>
    let h := readProgram out i
    h.segment.kind == 1 && h.segment.memsz != 0 && h.align == 4096 &&
      h.segment.vaddr % 2^47 != h.segment.offset % 2^47
    | throw "expected a nonempty page-aligned LOAD"
  let pos := number out 32 8 + 56*i + 48
  -- The second byte of little-endian p_align changes 4096 to 2048 or
  -- 12288. One keeps the power of two, the other keeps page divisibility.
  for byte in ([8,48] : List UInt8) do
    let changed := out.set! (pos+1) byte
    require (!(← inspect p changed)) s!"accepted altered p_align {byte.toNat * 256}"
  -- A larger power of two still divides into pages, but the two
  -- coordinates of this LOAD disagree modulo that alignment.
  let wide := (out.set! (pos+1) 0).set! (pos+5) 128
  require (!(← inspect p wide)) "accepted incongruent LOAD"

#print axioms subpage
end LinkReference.Equivalence.DriverImageStepped.Tests

def main (args : List String) : IO Unit := do
  let [a,b,out] := args | throw (IO.userError "expected a.o b.o out")
  match LinkReference.Equivalence.DriverImageStepped.Tests.replay
      (← IO.FS.readBinFile a) (← IO.FS.readBinFile b) (← IO.FS.readBinFile out) with
  | .ok _ => IO.println "native stepping passed and all three altered LOADs failed"
  | .error e => throw (IO.userError e)
