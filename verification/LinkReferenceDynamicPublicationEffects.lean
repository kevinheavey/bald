import LinkReferenceDynamicPublicationUses
import LinkReferenceDynamicResolverDemandProofs

/-! Execute eager invocations, then demand every lazy IFUNC twice.
The first demand publishes the result and the second checks the cache.
Read COPY bytes from the *destination* using the provider's relocated
pointer fields, never the provider's unrelocated file contents. -/
namespace LinkReference.Dynamic.Publication.MixedPair
open Relr.Elf Relr.Store Relr.Dynamic Resolver.Execution
open Relr.Dynamic.Mixed (Image)
open Relr.Dynamic.Runtime (Record)

inductive Place where
  | slot
  | object (location : Location)
  deriving DecidableEq, Repr

structure Site where
  owner : Name
  kind : Nat
  name : Name
  version : Option Version
  place : Place
  deriving DecidableEq, Repr

def site (o : Image) (r : Record) : Except String Site := do
  let some s := o.raw[r.index]? | throw "missing relocation symbol"
  let part ← region o r.offset (if r.kind == 5 then o.size r.index else 8)
  let place ← if [ascii ".got",ascii ".got.plt",ascii ".igot",ascii ".igot.plt"].contains part.name then
      pure Place.slot
    else pure (.object (← locate o r.offset))
  return ⟨o.dir.soname,r.kind,s.name,o.ver.entries[r.index]?.join,place⟩

inductive Outcome where
  | system
  | direct (value : Location) (addend : Nat)
  | indirect (resolver : Location) (addend : Nat)
  | copy (owner : Name) (bytes : List Part)
  deriving DecidableEq, Repr

def result (os : List Image) (p : Ifunc.Plan) : Except String Outcome := do
  match p.route with
  | .direct target => return .direct (← address os target) p.addend
  | .invoke pc => return .indirect (← address os pc) p.addend

structure Binding where
  key : Site
  delayed : Bool
  outcome : Outcome
  deriving DecidableEq, Repr

def binding (j : Job) (main : Option Nat) (os : List Image) (m : File) (o : Image)
    (r : Record) : Except String Binding := do
  let key ← site o r
  if !Extended.application j main o r then
    need (r.kind == 7 || r.kind == 6) "unsupported system relocation"
    return ⟨key,false,.system⟩
  match ← Runtime.recipe (Extended.config initial) os [] o r with
  | .ready (.copy src n size) =>
    let [d] := os.filter fun d => d.src.bias ≤ src && Runtime.holds d (src-d.src.bias) n
      | throw "missing copy source"
    need (size == n) "truncated copy"
    let parts ← payload os d m (o.src.bias+r.offset) (src-d.src.bias) n
    return ⟨key,false,.copy d.dir.soname parts⟩
  | .immediate p => return ⟨key,false,← result os p⟩
  | .ready (.jump _ (some p)) => return ⟨key,true,← result os p⟩
  | _ => throw "unexpected TLS or unresolved jump"

inductive Phase where
  | eager
  | demand
  | cached
  deriving DecidableEq, Repr

structure Invocation where
  phase : Phase
  site : Nat
  pc : Nat
  target : Nat
  addend : Nat
  deriving DecidableEq

def eager (a : Machine.Eager.Answer) : Invocation :=
  ⟨.eager,a.job.site,a.job.pc,a.result,a.job.addend⟩

def demand (e : Demand) : Invocation :=
  ⟨if e.hit then .cached else .demand,e.site,e.pc,e.target,0⟩

structure Event where
  phase : Phase
  slot : Site
  resolver : Location
  implementation : Location
  addend : Nat
  instructions : List Nat
  deriving DecidableEq, Repr

/-- Include the complete straight-line implementation through RET.
Branching or undecodable implementations need a separate code proof. -/
def leaf (d : Machine.Domain) (m : File) : Nat → Nat → Except String (List Nat)
  | 0, _ => throw "implementation instruction limit exhausted"
  | fuel+1, pc => do
    let some i := Machine.decode m pc | throw "undecodable IFUNC implementation"
    need (Machine.executable d m pc i.size) "unmapped IFUNC implementation"
    let bs := read m pc i.size
    match i.op with
    | .ret => return bs
    | .call .. | .branch .. => throw "expected a straight-line IFUNC implementation"
    | _ => return bs ++ (← leaf d m fuel (pc+i.size))

def event (d : Machine.Domain) (m : File) (fuel : Nat) (x : Invocation) : Except String Event := do
  let [o] := d.images.filter fun o => o.src.bias ≤ x.site && Runtime.holds o (x.site-o.src.bias) 8
    | throw "unknown resolver slot"
  let r ← atSite o (x.site-o.src.bias)
  let k ← site o r
  return ⟨x.phase,k,← address d.images x.pc,← address d.images x.target,x.addend,
    ← leaf d m fuel x.target⟩

variable {j : Job} {main : Option Nat} {o : Image} {fuel : Nat}
    {g : Extended.Group j main o initial}

def twice (d : Machine.Domain) := defaultSites d ++ defaultSites d

def invocations (answers : List Machine.Eager.Answer) (log : List Demand) :=
  answers.map eager ++ log.map demand

def Installed (xs : List Invocation) (m : File) :=
  ∀ x ∈ xs, read m x.site 8 = Runtime.word (x.target+x.addend)

instance (xs m) : Decidable (Installed xs m) := by unfold Installed; infer_instance

structure Execution (g : Extended.Group j main o initial) (fuel : Nat) where
  boot : Startup g fuel
  lazyCalls : Replay (domain boot.final) fuel true (Machine.cold boot.mem) (twice (domain boot.final))
  copies : CopiesAt j o boot.final.libs boot.final.batches.flatten
  stored : Installed (invocations boot.answers lazyCalls.log) lazyCalls.last.mem
  events : List Event
  observed : (invocations boot.answers lazyCalls.log).mapM
    (event (domain boot.final) lazyCalls.last.mem fuel) = .ok events

def execute (g : Extended.Group j main o initial) (fuel : Nat) : Except String (Execution g fuel) := do
  let boot ← start g fuel
  let final := boot.final
  let d := domain final
  let t ← replay d fuel true (Machine.cold boot.mem) (twice d)
  let ⟨copies⟩ ← Extended.require (CopiesAt j o final.libs final.batches.flatten)
    "invalid COPY binding, alias or extent"
  let xs := invocations boot.answers t.log
  let ⟨stored⟩ ← Extended.require (Installed xs t.last.mem) "incorrect installed resolver word"
  let ⟨events,observed⟩ ← Extended.witness (xs.mapM (event d t.last.mem fuel))
  return ⟨boot,t,copies,stored,events,observed⟩

def Execution.mem (x : Execution g fuel) := x.lazyCalls.last.mem
def Execution.calls (x : Execution g fuel) := x.lazyCalls.log.map Demand.call
def Execution.images (x : Execution g fuel) := o::x.boot.final.libs

theorem Execution.installed (x : Execution g fuel) :
    Agrees x.boot.final x.calls x.mem := by
  have h := history (h := []) ⟨x.boot.installed,fun _ => rfl⟩ x.lazyCalls.steps
  exact h.1

end LinkReference.Dynamic.Publication.MixedPair
