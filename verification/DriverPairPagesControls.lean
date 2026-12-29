import DriverPairPages
import SystemLink

/-! Run on a.o, b.o and the stripped out from the ld.bfd driver. Each
mutation must open and fail just the indicated reader checks. -/
namespace LinkReference.Equivalence.DriverPairPages.Controls
open SystemLink SystemLink.Meaning Relr.Elf

private def code : Program := ⟨⟨1,4096,0x401000,9,9⟩,5,4096,0x401000⟩
private def next (flags : Nat) : Program :=
  ⟨⟨1,4105,0x401009,2,2⟩,flags,4096,0x401009⟩

/-- A shared file translation really is allowed by NextLoad when flags
repeat. The second row begins exactly at the exclusive end of the first. -/
theorem repeated : NextLoad code (next 5) ∧ ¬ NextLoad code (next 6) ∧
    ¬ Relr.Dynamic.Place.Mir.up (code.segment.vaddr + code.segment.memsz) 4096 ≤
      (next 5).segment.vaddr := by decide

private def inspect (p : Selection) (b : ByteArray) : Result (Bool × Bool × Bool) := do
  let w : Places := {startup := some (0,0)}
  let c := Case.mk p w (← File.open b w.startup)
  return (c.stepped,c.pages,DriverProtectPair.wx c.view.access)

private def store64 (b : ByteArray) (pos n : Nat) : ByteArray :=
  (List.range 8).foldl (fun a i => a.set! (pos+i) (n / 256^i).toUInt8) b

def replay (a b out : ByteArray) : Result Unit := do
  let inputs : List Input := [.object (← ObjectFile.read "a.o" a),.object (← ObjectFile.read "b.o" b)]
  let (fate,index) ← settleNames {fixed := true, output := "out"} inputs
  let (chosen,atoms) ← trim inputs fate index
  let p : Selection := ⟨chosen.options,chosen.link,atoms.toArray,.ofList [0,1],[]⟩
  let [r,x,w,stack] := loads out | throw "expected four program headers"
  require (number out 32 8 == 64 && number out 54 2 == 56 && number out 16 2 == 2 &&
    [r,x,w].all (·.segment.kind == 1) && [r.flags,x.flags,w.flags] == [4,5,6] &&
    stack.segment.kind == 0x6474e551 && x.segment.filesz == 9 && w.segment.filesz == 2 &&
    w.segment.offset > 0 && w.segment.vaddr % 4096 == 0 &&
    x.segment.vaddr + x.segment.memsz < w.segment.vaddr &&
    w.segment.vaddr ≤ x.segment.vaddr + 4096) "expected the stripped PC32 pair"
  require ((← inspect p out) == (true,true,true)) "native checks failed"
  let rx := 64+56
  let rw := rx+56
  require ((← inspect p (store64 out (rx+48) 2048)) == (false,true,true)) "subpage alignment"
  require ((← inspect p (out.set! (rx+4) 7)) == (true,true,false)) "writable code"
  -- Keep congruence and byte separation while consuming the last byte of the RX page.
  let shifted := store64 (store64 (store64 out (rw+8) (w.segment.offset-1))
    (rw+16) (w.segment.vaddr-1)) (rw+24) (w.physical-1)
  require ((← inspect p shifted) == (true,false,false)) "shared RX/RW page"

#print axioms repeated
end LinkReference.Equivalence.DriverPairPages.Controls

def main (args : List String) : IO Unit := do
  let [a,b,out] := args | throw (IO.userError "expected a.o b.o out")
  IO.ofExcept (LinkReference.Equivalence.DriverPairPages.Controls.replay
    (← IO.FS.readBinFile a) (← IO.FS.readBinFile b) (← IO.FS.readBinFile out))
  IO.println "pair checks passed, rejected subpage alignment, writable code and shared page"
