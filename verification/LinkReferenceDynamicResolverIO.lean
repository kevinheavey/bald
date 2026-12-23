import LinkReferenceDynamicResolverDemand

namespace LinkReference.Dynamic.Resolver.Execution
open Relr.Dynamic

structure Options where
  fuel : Nat := 0
  sites : List Nat := []
  cache : Bool := true

private def sites : List String → List Nat → Except String (List Nat × List String)
  | "--bind-site"::arg::rest, rev => do
    let some p := arg.toNat? | throw "expected a decimal IFUNC site"
    sites rest (p::rev)
  | ["--bind-site"], _ => throw "missing IFUNC site"
  | rest, rev => .ok (rev.reverse,rest)

def options (args : List String) : Except String (Options × List String) := do
  let limit::rest := args | throw "missing resolver instruction budget"
  let some n := limit.toNat? | throw "expected a resolver instruction budget"
  let (cache,rest) := match rest with
    | "--bind-not"::tail => (false,tail)
    | _ => (true,rest)
  let (ps,opts) ← sites rest []
  return (⟨n,ps,cache⟩,opts)

/-- All addresses are in the reference load group's virtual space.
The last column reads the resulting word after the entire history. -/
def observe {j : Extended.Object} {main : Option Nat} {root : Mixed.Image} {ctx : Extended.Context}
    (opts : Options) (g : Extended.Group j main root initial ctx) : IO Unit := do
  let r ← IO.ofExcept (check g opts.fuel opts.sites opts.cache)
  let stored := Relr.Elf.peek 8 r.demands.last.mem
  for a in r.startup.answers do
    let x := a.job
    IO.println s!"eager {x.site} {x.pc} {a.result} {stored x.site}"
  for e in r.demands.log do
    let kind := if !opts.cache then "uncached" else if e.hit then "cached" else "lazy"
    IO.println s!"{kind} {e.site} {e.pc} {e.target} {stored e.site}"

end LinkReference.Dynamic.Resolver.Execution
