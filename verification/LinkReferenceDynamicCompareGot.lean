import LinkReferenceDynamicCompare

/-! Some linkers use a single GLOB_DAT word for the same import's
indirect calls and PLT stub. Others retain a lazy JUMP_SLOT. Follow
the machine instructions and the decoded requests in each image. -/
namespace LinkReference.Dynamic.Compare
open Relr.Dynamic Relr.Dynamic.PltX86 Relr.Elf

abbrev Operand := Sum Access Reference

def operands (j : Job) : List Operand :=
  j.fixups.indirect.map Sum.inl ++ j.calls.map Sum.inr

def mixedCaller (j : Job) (o : Dso) (code : Fetch) : Except String Nat := do
  need (!j.fixups.indirect.isEmpty) "expected a GOT operand"
  callerAt j o code ((j.fixups.indirect.map Access.offset) ++ (j.calls.map Reference.offset))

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

def checkedGlob (j : Job) (site sym : Nat) (s : Relr.Dynamic.Symbol) :
    Except String Binding := do
  let some imp := j.imports[sym-1]? | throw "unknown GOT import"
  need (!s.defined && s.weak == j.weakImports.contains imp &&
    s.name == imp.name && s.versionName == imp.version)
    "GOT reference differs"
  return ⟨site,s,false⟩

def destination (code : Fetch) (p : Nat) (width : Nat := 4) : Except String Nat := do
  let d := Relr.value (← code p 4)
  let target := rip (p+width) d
  need (disp target (p+width) == d) "RIP-relative address underflow"
  return target

def decode (j : Job) (o : Dso) (code : Fetch) (base : Nat) (op : Operand) :
    Except String Binding := do
  match op with
  | .inl r =>
    let site ← destination code (base+r.offset) r.operand.width
    let some s := globAt o site | throw "missing GLOB_DAT"
    checkedGlob j site r.sym s
  | .inr r =>
    let pc ← destination code (base+r.offset)
    let jump := if j.ibt then pc+4 else pc
    if j.ibt then need ((← code pc 4) == [243,15,30,250]) "missing ENDBR64 on indirect stub"
    need ((← code jump 2) == [255,37]) "invalid indirect stub"
    let site ← destination code (jump+2)
    if let some s := globAt o site then
      return ← checkedGlob j site r.sym s
    let (p,s) ← trace j o code base r
    return ⟨p,s,true⟩

variable {j : Job} {b : ByteArray}

def bindingTarget (g : Group j b) (base : Nat) (op : Operand) : Except String Nat := do
  let e ← decode j g.main (fetch g.main g.main.mem) base op
  need (decide (e.request ∈ g.main.rs)) "missing GOT or PLT request"
  let some v := resolve (scopeOf g.objects) e.sym | throw "unresolved GOT or PLT import"
  return v % 2^64

def observeGot (g : Group j b) : Except String (List Nat) := do
  let base ← mixedCaller j g.main (fetch g.main g.main.mem)
  (operands j).mapM (bindingTarget g base)

end LinkReference.Dynamic.Compare
