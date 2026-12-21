import LinkReferenceDynamicChainStep

/-! Use one global instruction budget for a PIE and all of its callees.
Each layout computes its own trace, including the result of every
invocation and the exact fields read through imported object pointers. -/
namespace LinkReference.Dynamic.Compare.Chain
open Relr.Dynamic Relr.Elf

variable {j : Job} {b : ByteArray} {g : Group j b}

def start (g : Group j b) (m : View g) : Except String (Cpu g) := do
  need (Exit.noHooks g.objects) "unsupported startup hooks"
  let some (_,pc) := j.startup | throw "expected a PIE entry point"
  let some p := j.pieces.find? (·.label == ".text") | throw "missing caller"
  let root : Member g := ⟨g.main,rootInScope g⟩
  let base ← callerAt j g.main (m.code root) (Code.fields j)
  need (number b 24 8 == base+pc && base+p.content.length < 2^47) "incorrect entry address"
  return {frame := ⟨⟨root,base,p.content.length,true⟩,pc,0⟩}

abbrev Result := List Event × Nat

def run (m : View g) : Nat → Cpu g → Except String Result
  | 0, _ => throw "unsupported or incomplete execution"
  | fuel+1, c => do
    match ← step m c with
    | .halt n => return ([],n)
    | .more es t =>
      let (rest,n) ← run m fuel t
      return (es++rest,n)

def observe (g : Group j b) : Except String Result := do
  let m := initial g
  run m 1024 (← start g m)

structure Agreement (j : Job) (b : ByteArray) (libs : List ByteArray) (status : Nat)
    extends Scope.Agreement j b libs where
  trace : List Event
  called : trace.any Event.called
  first : observe left = .ok (trace,status)
  second : observe right = .ok (trace,status)

def compare (j : Job) (other : ByteArray) (libs : List ByteArray) (status : Nat) :
    Except String (Agreement j other libs status) := do
  let a ← Scope.compare j other libs
  match l : observe a.left, r : observe a.right with
  | .error e,_ | _,.error e => throw e
  | .ok (xs,m),.ok (ys,n) =>
    if calls : xs.any Event.called then
      if same : xs = ys then
        if ok : m = status ∧ n = status then
          return ⟨a,xs,calls,ok.1 ▸ l,by rw [r,same,ok.2]⟩
      else throw "selected functions differ in calls, loads or return values"
      throw "different call trace or exit status"
    throw "expected an executed imported call"

end LinkReference.Dynamic.Compare.Chain
