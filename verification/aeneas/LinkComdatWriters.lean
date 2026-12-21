import LinkComdatShards
import LinkBatchRefines

/-! Both translated writers can consume the sharded COMDAT result.
Only the signatures actually loaded in this link need distinct keys. -/
open LinkLayout LinkObjects LinkPlan LinkResolve
namespace LinkReference.Batch

variable {r : Request} {j : Job} {l : Layout} {out : ByteArray}

def sharded (mode : GlobalValue.Mode) (r : Request) (p : Comdat.Routing) : SelectorFn :=
  withMasks mode r (Comdat.routed r p)

theorem sharded_agrees (mode : GlobalValue.Mode) (ready : prepare r = .ok j)
    (file : Implements j l out) (host : InCore r) (small : (catalog j).length ≤ 2^64)
    {p : Comdat.Routing} (route : Comdat.Compatible p ((select j.source.input).flatMap Object.groups)) :
    Agrees (sharded mode r p) r j l out := by
  apply all_parts ready file host
  exact resolvesUsing mode ready file host small (fun fits => Comdat.routed_ok ready fits route)

end LinkReference.Batch
