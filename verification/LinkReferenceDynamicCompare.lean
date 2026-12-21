import LinkReferenceDynamic

/-! Compare direct PLT calls with another PIE. Derive the address of the
caller's contribution from e_entry, then follow the instructions and
the physical JUMP_SLOT. Neither PLT order nor placement is shared. -/
namespace LinkReference.Dynamic.Compare
open Relr.Elf Relr.Dynamic Relr.Dynamic.PltX86

def executable (o : Dso) (p size : Nat) :=
  let b := o.src.bytes
  o.dir.ss.indexed.any fun (i,s) =>
    s.kind == 1 && s.vaddr ≤ p && p+size ≤ s.vaddr+s.filesz &&
    number b (number b 32 8 + 56*i + 4) 4 &&& 1 == 1

/-- Locate the original code in this file. All bytes except the
relocated displacements must still match, including each opcode. -/
def caller (j : Job) (o : Dso) : Except String Nat := do
  let some (path,start) := j.startup | throw "PLT comparison requires a PIE"
  let some p := j.pieces.find? (·.label == ".text") | throw "missing caller"
  let [interp] := o.dir.ss.filter (·.kind == 3) | throw "missing interpreter"
  let b := o.src.bytes
  let pc := number b 24 8
  need (o.src.elfType == 3 && pc ≥ start && !j.calls.isEmpty && o.dir.needed == j.needed &&
    interp.filesz == path.length+1 && interp.offset+interp.filesz ≤ b.size &&
    Relr.Store.read (bytes b) interp.offset interp.filesz == path ++ [0])
    "PIE, interpreter or dependencies differ"
  let base := pc-start
  need (executable o base p.content.length && p.content.indexed.all fun (i,x) =>
    o.mem (base+i) == x || j.calls.any fun r => r.offset ≤ i && i < r.offset+4)
    "changed caller instructions"
  return base

def jumps (o : Dso) : List (Nat × Relr.Dynamic.Symbol) :=
  o.rs.filterMap fun r => match r.expr with
    | .jump s => some (r.site,s)
    | _ => none

def trace (j : Job) (o : Dso) (base : Nat) (r : Reference) :
    Except String (Nat × Relr.Dynamic.Symbol) := do
  let p := base+r.offset
  let pc := rip (p+4) (peek 4 o.mem p)
  let some (site,rest) := indirect pc (Relr.Store.read o.mem pc 16)
    | throw "invalid PLT jump"
  let some (i,back) := pushed (pc+6) rest | throw "invalid PLT continuation"
  let some got := o.dir.ts.lookup 3 | throw "missing PLTGOT"
  let some (q,s) := (jumps o)[i]? | throw "bad PLT index"
  let some imp := j.imports[r.sym-1]? | throw "unknown import"
  need (executable o pc 16 && executable o back 12 && q == site &&
    peek 8 o.mem site == pc+6 &&
    header back (Relr.Store.read o.mem back 12) == some (got+8,got+16))
    "PLT resolver path differs"
  need (!s.defined && !s.weak && s.name == imp.name && s.versionName == imp.version)
    "PLT reference differs"
  return (site,s)

abbrev Group (j : Job) (b : ByteArray) :=
  Lazy.Group (j.root b) j.libraries policy []

variable {j : Job} {b : ByteArray}

def target (g : Group j b) (base : Nat) (r : Reference) : Except String Nat := do
  let (site,s) ← trace j g.main base r
  need (decide (Request.mk site (.jump s) ∈ g.main.rs)) "missing JUMP_SLOT"
  let some v := resolveWith false (scopeOf g.objects) s | throw "unresolved call"
  return v % 2^64

def observe (g : Group j b) : Except String (List Nat) := do
  let base ← caller j g.main
  j.calls.mapM (target g base)

abbrev Reader (j : Job) := {b : ByteArray} → Group j b → Except String (List Nat)

structure Agreement (j : Job) (other : ByteArray) (read : Reader j) where
  reference : ByteArray
  fresh : link j = .ok reference
  left : Group j reference
  right : Group j other
  values : List Nat
  lean : read left = .ok values
  alternate : read right = .ok values

def compareWith (j : Job) (other : ByteArray) (read : Reader j) :
    Except String (Agreement j other read) := do
  match h : link j with
  | .error e => throw e
  | .ok b =>
    let left ← Lazy.verify (j.root b) j.libraries policy
    let right ← Lazy.verify (j.root other) j.libraries policy
    match l : read left, r : read right with
    | .error e,_ | _,.error e => throw e
    | .ok xs,.ok ys =>
      if eq : xs = ys then return ⟨b,h,left,right,xs,l,eq.symm ▸ r⟩
      throw "dynamic observations differ"

end LinkReference.Dynamic.Compare
