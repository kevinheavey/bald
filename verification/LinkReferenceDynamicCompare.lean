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

/-- A program and its libraries, in the order in which the loader found them. -/
abbrev Loaded (src : Source) (files : List Source) := Lazy.Group src files policy []

end LinkReference.Dynamic.Compare
