import LinkReferenceDynamicCompareLocal

/-! Recover each contribution independently in a PIE or shared object.
All of its exported labels must agree on a single base address. -/
namespace LinkReference.Dynamic.Compare
open Relr.Elf Relr.Dynamic

/-- Restrict instruction fetches to file-backed executable code outside
every possible loader write. Use the same check in both images. -/
def fetch (o : Dso) (mem : Relr.Store.File) : Fetch := fun p n => do
  let b := o.src.bytes
  need (o.dir.ss.indexed.any fun (i,s) =>
    s.kind == 1 && s.vaddr ≤ p && p+n ≤ s.vaddr+s.filesz &&
    number b (number b 32 8 + 56*i + 4) 4 &&& 3 == 1) "unmapped or writable code"
  if _ : ∀ r ∈ o.rs, r.site+8 ≤ p ∨ p+n ≤ r.site then
    return Relr.Store.read mem p n
  throw "relocation overlaps code"

end LinkReference.Dynamic.Compare
