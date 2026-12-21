import LinkReferenceDynamicCompare

/-! Recover the address of one writable contribution from its exports.
Compare the relocated payload in memory, never the file offsets, raw
pointer cells or the order of the two dynamic symbol tables. -/
namespace LinkReference.Dynamic.Compare
open Relr.Dynamic Relr.Elf

def data (j : Job) := j.pieces.find? (·.label == ".data")

def Separate (o : Dso) (p n : Nat) :=
  ∀ x ∈ jumps o, x.1+8 ≤ p ∨ p+n ≤ x.1

instance (o : Dso) (p n : Nat) : Decidable (Separate o p n) := by
  unfold Separate
  infer_instance

def region (j : Job) (o : Dso) : Except String (Nat × Nat) := do
  let some p := data j | throw "missing .data contribution"
  let base ← sharedBase j o p
  let n := p.content.length
  let b := o.src.bytes
  need (o.dir.ss.indexed.any fun (i,s) => s.kind == 1 && s.vaddr ≤ base && base+n ≤ s.vaddr+s.memsz &&
      number b (number b 32 8 + 56*i + 4) 4 == 6) "data placement differs"
  return (base,n)

def observeData {j b} (g : Group j b) : Except String (List Nat) := do
  let (p,n) ← region j g.main
  if Separate g.main p n then
    return Relr.Store.read (g.after g.main []).mem p n
  throw "PLT writes overlap data"

end LinkReference.Dynamic.Compare
