import LinkReferenceDynamic

/-! Recover each contribution independently in a PIE or shared object.
All of its exported labels must agree on a single base address. -/
namespace LinkReference.Dynamic.Compare
open Relr.Elf Relr.Dynamic

def address (o : Dso) (x : Export) : Except String Nat := do
  let [(i,_)] := o.symbols.indexed.filter fun (_,s) =>
    publicRow s && s.name == x.name && s.versionName == x.version.map Version.name &&
    s.hiddenVersion == (x.nondefault && (o.dir.ts.lookup 0x6ffffff0).isSome)
    | throw "missing or ambiguous export"
  let some raw := o.raw[i]? | throw "missing dynamic symbol"
  let some table := o.dir.ts.lookup 6 | throw "missing DT_SYMTAB"
  need (raw.shndx < 0xff00 && raw.info == x.info && raw.visibility == x.other &&
    peek 8 o.mem (table+24*i+16) == x.size && raw.value ≥ x.value) "different export attributes"
  return raw.value-x.value

def sharedBase (j : Job) (o : Dso) (p : Piece) : Except String Nat := do
  need (j.startup.isNone && o.src.elfType == 3 && o.dir.soname == j.soname && o.dir.needed == j.needed)
    "shared object identity or dependencies differ"
  let defs := j.exports.filter (·.sect == p.sec.index)
  let base::rest ← defs.mapM (address o) | throw "no export to locate contribution"
  need (rest.all (· == base) && base%p.align == 0) "inconsistent export placement"
  return base

private def pieBase (j : Job) (o : Dso) (path : Name) (start : Nat) : Except String Nat := do
  let [interp] := o.dir.ss.filter (·.kind == 3) | throw "missing interpreter"
  let b := o.src.bytes
  let pc := number b 24 8
  need (o.src.elfType == 3 && pc ≥ start && o.dir.needed == j.needed &&
    interp.filesz == path.length+1 && interp.offset+interp.filesz ≤ b.size &&
    Relr.Store.read (bytes b) interp.offset interp.filesz == path ++ [0])
    "PIE, interpreter or dependencies differ"
  return pc-start

abbrev Fetch := Nat → Nat → Except String (List Nat)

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

/-- All bytes except the relocated displacements must still match,
including each opcode. A DSO may lack an entry point. -/
def callerAt (j : Job) (o : Dso) (code : Fetch) (fields : List Nat) : Except String Nat := do
  let some p := j.pieces.find? (·.label == ".text") | throw "missing caller"
  let base ← match j.startup with
    | some (path,start) => pieBase j o path start
    | none => sharedBase j o p
  let xs ← code base p.content.length
  need (base%p.align == 0 && (p.content.zip xs).indexed.all fun (i,x,y) =>
    x == y || fields.any fun off => off ≤ i && i < off+4)
    "changed caller instructions"
  return base

def caller (j : Job) (o : Dso) (code : Fetch) : Except String Nat := do
  need (!j.calls.isEmpty) "expected at least one PLT call"
  callerAt j o code (j.calls.map Reference.offset)

end LinkReference.Dynamic.Compare
