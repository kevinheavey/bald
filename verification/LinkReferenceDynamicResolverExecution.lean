import DynMachineEager
import LinkReferenceDynamicExtended

/-! Execute the actual resolvers of a checked reference link. The initial
group has placeholder answers. Restore the pending words before entering
the first resolver, then lower the same objects with the computed answers.
An external startup word has no known value in a file snapshot. -/
namespace LinkReference.Dynamic.Resolver
open Relr.Elf Relr.Store Relr.Dynamic Relr.Dynamic.Runtime
open Relr.Dynamic.Machine (Domain Session)

variable {j : Extended.Object} {main : Option Nat} {root : Mixed.Image}
    {answer : Ifunc.Returns} {ctx : Extended.Context}

def memoryAfter (g : Extended.Group j main root answer ctx) (h : List Runtime.Call) :=
  loaded (mapped (ctx.hosts ++ root::g.libs)) g.batches.flatten h

namespace Execution

def initial : Ifunc.Returns := fun _ _ => 0

def scope (g : Extended.Group j main root answer ctx) := ctx.hosts ++ root::g.libs

def jobs (g : Extended.Group j main root answer ctx) : List Machine.Eager.Job :=
  (root::g.libs).reverse.flatMap fun o =>
    ((Records o).filter fun r => Extended.application j main o r ctx).filterMap
      (Machine.Eager.plan (Extended.config initial) (scope g) o)

def unavailable (g : Extended.Group j main root answer ctx) : List (Nat × Nat) :=
  let unknown := (scope g).flatMap fun o =>
    (Records o).filterMap fun r =>
      if r.padding || (!(ctx.hosts.any (·.dir.soname == o.dir.soname)) && Extended.application j main o r ctx) then none
      else some (o.src.bias+r.offset, if r.kind == 5 then o.size r.index else if r.kind == 36 then 16 else 8)
  unknown ++ (scope g).filterMap fun o => (o.dir.ts.lookup 3).map fun got => (o.src.bias+got,24)

def domain (g : Extended.Group j main root answer ctx) : Domain :=
  ⟨scope g,g.batches.flatten,unavailable g⟩

def staged (g : Extended.Group j main root initial ctx) :=
  let m := mapped (scope g)
  queue (memoryAfter g []) ((jobs g).map fun x => ⟨x.site,read m x.site 8⟩)

/-- Resolver side effects outside the relocation sites survive. -/
def Agrees (g : Extended.Group j main root answer ctx) (h : List Runtime.Call) (m : File) :=
  ∀ c ∈ g.batches.flatten, read m c.site c.size = read (memoryAfter g h) c.site c.size

instance (g : Extended.Group j main root answer ctx) (h m) : Decidable (Agrees g h m) := by
  unfold Agrees
  infer_instance

def Targets (d : Domain) (ys : List Machine.Eager.Answer) (m : File) :=
  ∀ a ∈ ys, Machine.Eager.answers ys a.job.site a.job.pc = a.result ∧
    Machine.executable d m a.result 1

instance (d ys m) : Decidable (Targets d ys m) := by
  unfold Targets
  infer_instance

structure Startup (g : Extended.Group j main root initial ctx) (fuel : Nat) where
  answers : List Machine.Eager.Answer
  mem : File
  runs : Machine.Eager.Runs (domain g) fuel (staged g) (jobs g) answers mem
  exactJobs : answers.map Machine.Eager.Answer.job = jobs g
  targets : Targets (domain g) answers mem
  final : Extended.Group j main root (Machine.Eager.answers answers) ctx
  same : final.libs = g.libs
  installed : Agrees final [] mem

theorem sameLibs {f : Ifunc.Returns} (a : Extended.Group j main root answer ctx)
    (b : Extended.Group j main root f ctx) : a.libs = b.libs := by
  have files := Except.ok.inj (a.read.symm.trans b.read)
  have h := a.discovery
  rw [files] at h
  rw [a.ordered,b.ordered,files,Except.ok.inj (h.symm.trans b.discovery)]

def start (g : Extended.Group j main root initial ctx) (fuel : Nat) : Except String (Startup g fuel) := do
  need (!ctx.defer && ctx.hosts.all fun o => (records o).isOk) "missing host relocation snapshot"
  match h : Machine.Eager.install (domain g) fuel (staged g) (jobs g) with
  | none => throw "unsupported or incomplete eager resolver execution"
  | some (ys,m) =>
    let ⟨targets⟩ ← Extended.require (Targets (domain g) ys m) "invalid eager resolver target"
    let f ← Extended.groupFrom j main root (Machine.Eager.answers ys) g.files g.read ctx
    let ⟨installed⟩ ← Extended.require (Agrees f [] m) "resolver results disagree with relocation words"
    let steps := Machine.Eager.executed h
    return ⟨ys,m,steps.1,steps.2,targets,f,sameLibs f g,installed⟩

end Execution
end LinkReference.Dynamic.Resolver
