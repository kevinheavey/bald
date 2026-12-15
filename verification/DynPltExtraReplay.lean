import DynPltExtra
import DynFlowInput
open Relr Relr.Dynamic Flow.Input PltExtra Relr.Elf
local instance (a b : Nat) : Decidable (PltX86.fits a b) := by unfold PltX86.fits; infer_instance

private def test (data : ByteArray) (n : Nat) (ret now : Bool) : Except String (List Nat) := do
  let ss ← sections data false
  let plt ← find ss ".plt" 1
  let got ← find ss ".got.plt" 1
  let rela ← find ss ".rela.plt" 4
  let p := plt.addr
  let g := got.addr
  let b := Elf.bytes data
  let get := Store.read b
  need (got.size ≥ 24 + 8*n && rela.size ≥ 24*n && rela.stride == 24) "short PLT tables"
  let h := if now then 32 else 48
  let w := if now then 16 else 32
  if ret then
    need (plt.size == h+n*w && get plt.off h == headCode p g now &&
      (now || (decide (PltX86.fits (g+8) (p+6)) && decide (PltX86.fits (g+16) (p+13)))))
      "retpoline header"
    for i in [:n] do
      let a := h+i*w
      let pc := p+a
      let slot := g+24+8*i
      let r := relAt data rela i
      need (r.offset == slot && r.kind == 7 && r.sym > 0 && r.addend == 0) "jump relocation"
      need (get (plt.off+a) w == entry p pc slot i now &&
        Elf.number data (got.off+24+8*i) 8 == (if now then 0 else pc+17)) "retpoline slot"
      need (decide (PltX86.fits slot (pc+7)) && (if now then decide (PltX86.fits p (pc+12))
        else decide (PltX86.fits (p+32) (pc+12) ∧ PltX86.fits (p+18) (pc+17) ∧
          PltX86.fits p (pc+27) ∧ i < 2^31))) "entry out of range"
      let mem := fun dest addr =>
        if addr == slot then dest else if addr == g+8 then 41 else if addr == g+16 then 43 else 0
      let run := dispatch (get plt.off h) (get (plt.off+a) w) p pc now
      need (run (mem 777) [12] == some (777,[12]) &&
        (now || run (mem (pc+17)) [12] == some (43,[41,i,12]))) "retpoline stack"
    return [plt.off,plt.off+h-16,plt.off+h+3,plt.off+h+8,got.off+24,rela.off+8]
  let d ← readDir data
  let some code := d.ts.lookup 0x6ffffef6 | throw "missing TLSDESC_PLT"
  let some slot := d.ts.lookup 0x6ffffef7 | throw "missing TLSDESC_GOT"
  let a := 16+n*16
  let off := plt.off+a
  need (code == p+a && plt.size == a+16 && get off 16 == descriptor code g slot &&
    decide (PltX86.fits (g+8) (code+10) ∧ PltX86.fits slot (code+16))) "descriptor stub"
  let mem := fun addr => if addr == slot then 43 else if addr == g+8 then 41 else 0
  need (invoke (get off 16) code 19 mem [12] == (43,19,[41,12])) "descriptor stack"
  return [off,off+4,off+6,off+10,off+12,off+15]

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected directory")
  let mut count := 0
  for n in [1,2,17,64,130] do
    for mode in ["lazy","now","gnu","ibt"] do
      let b ← IO.FS.readBinFile s!"{dir}/{mode}{n}.so"
      let replay := fun file => test file n (mode == "lazy" || mode == "now") (mode == "now")
      let positions ← IO.ofExcept (replay b)
      for pos in positions do
        let bad := b.set! pos (b[pos]! ^^^ 1)
        if let .ok _ := replay bad then throw (IO.userError s!"accepted change at {pos}")
        count := count+1
  IO.println s!"x86-64 PLT: 428 retpoline slots and 10 GNU TLS resolver stubs, {count} changes rejected"
