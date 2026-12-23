import LinkReferenceDynamicCompare

/-! Some linkers use a single GLOB_DAT word for the same import's
indirect calls and PLT stub. Others retain a lazy JUMP_SLOT. Follow
the machine instructions and the decoded requests in each image. -/
namespace LinkReference.Dynamic.Compare
open Relr.Dynamic Relr.Dynamic.PltX86 Relr.Elf

structure Binding where
  site : Nat
  sym : Relr.Dynamic.Symbol
  jump : Bool

def Binding.request (e : Binding) : Request :=
  ⟨e.site, if e.jump then .jump e.sym else .glob e.sym⟩

def globAt (o : Dso) (site : Nat) :=
  o.rs.findSome? fun r => match r.expr with
    | .glob s => if r.site == site then some s else none
    | _ => none

def destination (code : Fetch) (p : Nat) (width : Nat := 4) : Except String Nat := do
  let d := Relr.value (← code p 4)
  let target := rip (p+width) d
  need (disp target (p+width) == d) "RIP-relative address underflow"
  return target

end LinkReference.Dynamic.Compare
