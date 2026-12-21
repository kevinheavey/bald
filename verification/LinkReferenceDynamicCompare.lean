import LinkReferenceDynamicLocation

/-! Follow the caller's relocation through the PLT and JUMP_SLOT.
Neither PLT order nor placement is shared between images. -/
namespace LinkReference.Dynamic.Compare
open Relr.Elf Relr.Dynamic Relr.Dynamic.PltX86

abbrev jumps := Lazy.jumpSlots

/-- Check both paths through a PLT entry. A nested caller has no ET_REL
input in the command, so expose the physical request separately. -/
def stub (o : Dso) (code : Fetch) (pc : Nat) :
    Except String (Nat × Relr.Dynamic.Symbol) := do
  let some (site,rest) := indirect pc (← code pc 16)
    | throw "invalid PLT jump"
  let some (i,back) := pushed (pc+6) rest | throw "invalid PLT continuation"
  let some got := o.dir.ts.lookup 3 | throw "missing PLTGOT"
  let some (q,s) := (jumps o)[i]? | throw "bad PLT index"
  -- The cold initializer comes from the file, even on a hot invocation.
  let resolver ← code back 12
  need (q == site && peek 8 o.mem site == pc+6 &&
    header back resolver == some (got+8,got+16))
    "PLT resolver path differs"
  return (site,s)

def trace (j : Job) (o : Dso) (code : Fetch) (base : Nat) (r : Reference) :
    Except String (Nat × Relr.Dynamic.Symbol) := do
  let p := base+r.offset
  let pc := rip (p+4) (Relr.value (← code p 4))
  let (site,s) ← stub o code pc
  let some imp := j.imports[r.sym-1]? | throw "unknown import"
  need (!s.defined && s.weak == j.weakImports.contains imp &&
    s.name == imp.name && s.versionName == imp.version)
    "PLT reference differs"
  return (site,s)

abbrev Group (j : Job) (b : ByteArray) :=
  Lazy.Group (j.root b) j.libraries policy []

variable {j : Job} {b : ByteArray}

def target (g : Group j b) (base : Nat) (r : Reference) : Except String Nat := do
  let (site,s) ← trace j g.main (fetch g.main g.main.mem) base r
  need (decide (Request.mk site (.jump s) ∈ g.main.rs)) "missing JUMP_SLOT"
  let some v := resolveWith false (scopeOf g.objects) s | throw "unresolved call"
  return v % 2^64

def observe (g : Group j b) : Except String (List Nat) := do
  let base ← caller j g.main (fetch g.main g.main.mem)
  j.calls.mapM (target g base)

abbrev Reader (j : Job) := {b : ByteArray} → Group j b → Except String (List Nat)

structure Agreement (j : Job) (other : ByteArray) (read : Reader j) where
  reference : ByteArray
  fresh : link j = .ok reference
  left : Group j reference
  right : Group j other
  paths : SearchPath j left.main.src.bytes left.main.dir ∧
    SearchPath j right.main.src.bytes right.main.dir
  binding : j.binding.Matches left.main ∧ j.binding.Matches right.main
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
    if binding : j.binding.Matches left.main ∧ j.binding.Matches right.main then
      if paths : SearchPath j left.main.src.bytes left.main.dir ∧
          SearchPath j right.main.src.bytes right.main.dir then
        match l : read left, r : read right with
        | .error e,_ | _,.error e => throw e
        | .ok xs,.ok ys =>
          if eq : xs = ys then return ⟨b,h,left,right,paths,binding,xs,l,eq.symm ▸ r⟩
          throw "dynamic observations differ"
      throw "dynamic search paths differ"
    throw "symbolic binding differs"

end LinkReference.Dynamic.Compare
