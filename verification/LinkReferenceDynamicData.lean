import LinkReferenceDynamicCompare

/-! Recover the address of one writable contribution from its exports.
Compare the relocated payload in memory, never the file offsets, raw
pointer cells or the order of the two dynamic symbol tables. -/
namespace LinkReference.Dynamic.Compare
open Relr.Dynamic Relr.Elf

def data (j : Job) := j.pieces.find? (·.label == ".data")

def address (o : Dso) (x : Export) : Except String Nat := do
  let [(i,_)] := o.symbols.indexed.filter fun (_,s) =>
    publicRow s && s.name == x.name && s.versionName == x.version.map Version.name &&
    s.hiddenVersion == x.version.any (·.hidden)
    | throw "missing or ambiguous data export"
  let some raw := o.raw[i]? | throw "missing dynamic symbol"
  let some table := o.dir.ts.lookup 6 | throw "missing DT_SYMTAB"
  need (raw.shndx < 0xff00 && raw.info == x.info && raw.visibility == 0 &&
    peek 8 o.mem (table+24*i+16) == x.size && raw.value ≥ x.value) "different export attributes"
  return raw.value-x.value

def Separate (o : Dso) (p n : Nat) :=
  ∀ x ∈ jumps o, x.1+8 ≤ p ∨ p+n ≤ x.1

instance (o : Dso) (p n : Nat) : Decidable (Separate o p n) := by
  unfold Separate
  infer_instance

def region (j : Job) (o : Dso) : Except String (Nat × Nat) := do
  let some p := data j | throw "missing .data contribution"
  need (j.startup.isNone && o.dir.soname == j.soname && o.dir.needed == j.needed)
    "shared object identity or dependencies differ"
  let defs := j.exports.filter (·.sect == p.sec.index)
  let base::rest ← defs.mapM (address o) | throw "no data export to locate contribution"
  let n := p.content.length
  let b := o.src.bytes
  need (rest.all (· == base) && base%p.align == 0 &&
    o.dir.ss.indexed.any fun (i,s) => s.kind == 1 && s.vaddr ≤ base && base+n ≤ s.vaddr+s.memsz &&
      number b (number b 32 8 + 56*i + 4) 4 == 6) "data placement differs"
  return (base,n)

def observeData {j b} (g : Group j b) : Except String (List Nat) := do
  let (p,n) ← region j g.main
  if Separate g.main p n then
    return Relr.Store.read (g.after g.main []).mem p n
  throw "PLT writes overlap data"

end LinkReference.Dynamic.Compare
