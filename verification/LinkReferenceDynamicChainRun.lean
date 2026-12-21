import LinkReferenceDynamicChainStep

/-! One budget per execution covers the entry and all callees. A
successful observation records a terminating run. Callers can search
for a sufficient budget without a fixed instruction limit. -/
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

def exhausted := "unsupported or incomplete execution (instruction budget exhausted)"
def defaultFuel : Nat := 1024
def budget (attempt : Nat) := defaultFuel * 2^attempt

/-- Keep the trace in reverse order until exit so long executions
do not consume one native stack frame per modeled instruction. -/
def walk (m : View g) : Nat → Cpu g → List Event → Except String Result
  | 0, _, _ => .error exhausted
  | fuel+1, c, rev =>
    match step m c with
    | .error e => .error e
    | .ok (.halt n) => .ok (rev.reverse,n)
    | .ok (.more es t) => walk m fuel t (es.reverse ++ rev)

def run (m : View g) (fuel : Nat) (c : Cpu g) := walk m fuel c []

def observe (g : Group j b) (fuel := defaultFuel) : Except String Result := do
  let m := initial g
  run m fuel (← start g m)

structure AgreementAt (j : Job) (b : ByteArray) (libs : List ByteArray) (status fuel : Nat)
    extends Scope.Agreement j b libs where
  trace : List Event
  called : trace.any Event.called
  first : observe left fuel = .ok (trace,status)
  second : observe right fuel = .ok (trace,status)

abbrev Agreement (j : Job) (b : ByteArray) (libs : List ByteArray) (status : Nat) :=
  AgreementAt j b libs status defaultFuel

def certify {libs : List ByteArray} (a : Scope.Agreement j b libs) (status fuel : Nat) :
    Except String (AgreementAt j b libs status fuel) := do
  match l : observe a.left fuel, r : observe a.right fuel with
  | .error e,.error f => throw (if e == exhausted then f else e)
  | .error e,_ | _,.error e => throw e
  | .ok (xs,m),.ok (ys,n) =>
    if calls : xs.any Event.called then
      if same : xs = ys then
        if ok : m = status ∧ n = status then
          return ⟨a,xs,calls,ok.1 ▸ l,by rw [r,same,ok.2]⟩
      else throw "selected functions differ in calls, loads or return values"
      throw "different call trace or exit status"
    throw "expected an executed imported call"

def compare (j : Job) (other : ByteArray) (libs : List ByteArray) (status : Nat) :
    Except String (Agreement j other libs status) := do
  certify (← Scope.compare j other libs) status defaultFuel

end LinkReference.Dynamic.Compare.Chain
