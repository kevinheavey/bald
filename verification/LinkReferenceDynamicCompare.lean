import LinkReferenceDynamicLocation
import LinkReferenceDynamicIbt

/-! Follow the caller's relocation through the PLT and JUMP_SLOT.
Neither PLT order nor placement is shared between images. -/
namespace LinkReference.Dynamic.Compare
open Relr.Elf Relr.Dynamic Relr.Dynamic.PltX86

abbrev jumps := Lazy.jumpSlots

/-- Check both paths through a PLT entry. A nested caller has no ET_REL
input in the command, so expose the physical request separately. -/
def stubAt {α : Type} (d : DynDir) (m : Relr.Store.File) (entry : Nat → Option (Nat × α))
    (code : Fetch) (pc : Nat) : Except String (Nat × α) := do
  let bytes ← code pc 16
  let split := bytes.take 4 == [243,15,30,250]
  let some (site,rest) := callable pc bytes | throw "invalid PLT jump"
  -- The cold initializer comes from the file, even on a hot invocation.
  let cold := peek 8 m site
  let (i,back) ← if split then do
      let tail ← code cold 16
      need (pc%16 == 0 && rest == [102,15,31,68,0,0] &&
        tail.take 4 == [243,15,30,250] && tail.drop 14 == [102,144]) "invalid split PLT"
      let some path := lazyPath cold tail | throw "invalid split PLT continuation"
      pure path
    else do
      let some path := pushed (pc+6) rest | throw "invalid PLT continuation"
      pure path
  let some got := d.ts.lookup 3 | throw "missing PLTGOT"
  let some (q,s) := entry i | throw "bad PLT index"
  let resolver ← code back 12
  need (q == site && cold == (if split then back+16*(i+1) else pc+6) &&
    header back resolver == some (got+8,got+16))
    "PLT resolver path differs"
  return (site,s)

def stub (o : Dso) (code : Fetch) (pc : Nat) :=
  stubAt o.dir o.mem (fun i => (jumps o)[i]?) code pc

def trace (j : Job) (o : Dso) (code : Fetch) (base : Nat) (r : Reference) :
    Except String (Nat × Relr.Dynamic.Symbol) := do
  let p := base+r.offset
  let pc := rip (p+4) (Relr.value (← code p 4))
  if j.ibt then need ((← code pc 4) == [243,15,30,250]) "missing ENDBR64 on PLT call"
  let (site,s) ← stub o code pc
  let some imp := j.imports[r.sym-1]? | throw "unknown import"
  need (!s.defined && s.weak == j.weakImports.contains imp &&
    s.name == imp.name && s.versionName == imp.version)
    "PLT reference differs"
  return (site,s)

/-- A program and its libraries, in the order in which the loader found them. -/
abbrev Loaded (src : Source) (files : List Source) := Lazy.Group src files policy []

abbrev Group (j : Job) (b : ByteArray) := Loaded (j.root b) j.libraries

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
  protection : Ibt.Root j other

def compareWith (j : Job) (other : ByteArray) (read : Reader j) :
    Except String (Agreement j other read) := do
  let ⟨props⟩ ← Ibt.checkRoot j other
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
          if eq : xs = ys then return ⟨b,h,left,right,paths,binding,xs,l,eq.symm ▸ r,props⟩
          throw "dynamic observations differ"
      throw "dynamic search paths differ"
    throw "symbolic binding differs"

end LinkReference.Dynamic.Compare
