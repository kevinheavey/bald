import LinkReferenceDynamicResolverExecution

/-! A demand names only the relocation site. Lookup supplies the PC.
With caching, later calls reuse the first result. With LD_BIND_NOT,
each call executes the resolver with all prior machine effects. -/
namespace LinkReference.Dynamic.Resolver.Execution
open Relr.Elf Relr.Store Relr.Dynamic Relr.Dynamic.Runtime
open Relr.Dynamic.Machine (Domain Session)

structure Demand where
  site : Nat
  pc : Nat
  target : Nat
  hit : Bool
  deriving Repr, DecidableEq

def Demand.call (e : Demand) : Runtime.Call := ⟨e.site,fun _ _ => e.target⟩

structure Turn (d : Domain) (fuel : Nat) (cache : Bool) (s : Session) (e : Demand) (t : Session) : Prop where
  found : Machine.resolver d e.site = some e.pc
  cached : s.cached e.site = e.hit
  bound : Machine.bind d fuel cache s e.site = some (e.target,t)
  executable : Machine.executable d t.mem e.target 1

inductive Steps (d : Domain) (fuel : Nat) (cache : Bool) : Session → List Demand → Session → Prop
  | nil (s) : Steps d fuel cache s [] s
  | cons {s e t es u} (head : Turn d fuel cache s e t) (tail : Steps d fuel cache t es u) :
      Steps d fuel cache s (e::es) u

structure Replay (d : Domain) (fuel : Nat) (cache : Bool) (s : Session) (sites : List Nat) where
  log : List Demand
  last : Session
  schedule : log.map Demand.site = sites
  steps : Steps d fuel cache s log last

def replay (d : Domain) (fuel : Nat) (cache : Bool) (s : Session) :
    (sites : List Nat) → Except String (Replay d fuel cache s sites)
  | [] => .ok ⟨[],s,rfl,.nil s⟩
  | p::ps => do
    match found : Machine.resolver d p with
    | none => throw "expected a delayed IFUNC site"
    | some pc =>
      match bound : Machine.bind d fuel cache s p with
      | none => throw "unsupported or incomplete lazy resolver execution"
      | some (v,t) =>
        let ⟨exec⟩ ← Extended.require (Machine.executable d t.mem v 1) "invalid lazy resolver target"
        let e : Demand := ⟨p,pc,v,s.cached p⟩
        let tail ← replay d fuel cache t ps
        return ⟨e::tail.log,tail.last,by simp [tail.schedule,e],.cons ⟨found,rfl,bound,exec⟩ tail.steps⟩

/-- With no explicit history, demand each deferred resolver once in
discovery and relocation order. -/
def defaultSites (d : Domain) :=
  d.cells.filterMap fun c =>
    if (Machine.resolver d c.site).isSome then some c.site else none

variable {j : Extended.Object} {main : Option Nat} {root : Mixed.Image} {ctx : Extended.Context}

def requests (d : Domain) (sites : List Nat) :=
  if sites.isEmpty then defaultSites d else sites

structure Report (g : Extended.Group j main root initial ctx) (fuel : Nat) (sites : List Nat) (cache := true) where
  startup : Startup g fuel
  demands : Replay (domain startup.final) fuel cache (Machine.cold startup.mem) (requests (domain startup.final) sites)
  nonempty : startup.answers ≠ [] ∨ demands.log ≠ []

/-- The structural loader installs the first result for each site in
its history. Uncached demands leave that history empty. -/
def Report.loaderCalls {g : Extended.Group j main root initial ctx} {fuel : Nat}
    {sites : List Nat} {cache : Bool} (r : Report g fuel sites cache) :=
  if cache then r.demands.log.map Demand.call else []

def check (g : Extended.Group j main root initial ctx) (fuel : Nat) (sites : List Nat)
    (cache := true) : Except String (Report g fuel sites cache) := do
  let a ← start g fuel
  let d := domain a.final
  let t ← replay d fuel cache (Machine.cold a.mem) (requests d sites)
  let ⟨used⟩ ← Extended.require (a.answers ≠ [] ∨ t.log ≠ []) "expected a resolver invocation"
  return ⟨a,t,used⟩

end LinkReference.Dynamic.Resolver.Execution
