import LinkBatchPhysical
import LinkSelectionStrict

/-! Compare both Rust selectors at real image sites. Ordinary names
can use the LLD policy even if unrelated names have GNU unique rows. -/
open Aeneas Aeneas.Std Result
open LinkReference.Extracted LinkLayout LinkObjects LinkPlan LinkResolve
open bald_resolve_binding.bald_resolve_types
namespace LinkReference.Batch
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def lld (mode : GlobalValue.Mode) (r : Request) : SelectorFn :=
  fun j => usingSelection Interleaved.lldSelect (Comdat.surviving r) (GlobalValue.assign mode r j) j

def OrdinaryName (j : Job) (k : Nat) :=
  ∀ d ∈ Selector.rows (unmasked j.source.input) k, d.binding ≠ 10

def OrdinaryUses (j : Job) :=
  ∀ a ∈ sites j.source (oracle j.source.input), ∀ k, a.key = some k → OrdinaryName j k

variable {r : Request} {j : Job} {l : Layout} {out : ByteArray} {mode : GlobalValue.Mode}

theorem lld_query (ready : prepare r = .ok j) (host : InCore r) (g : Global)
    (q : Option Nat) (weak : Bool) (plain : ∀ k, q = some k → OrdinaryName j k) :
    lld mode r j l g q weak = resolve mode r j l g q weak := by
  cases q with
  | none => rfl
  | some k =>
    simp only [lld,resolve,withMasks,usingAssignment,usingSelection,
      Selection.catalog_ok ready (Comdat.surviving_ok ready host.inMemory),bind_ok,
      Interleaved.policies_select ready _ k (plain k rfl)]

theorem lld_agrees (mode : GlobalValue.Mode) (ready : prepare r = .ok j)
    (image : Implements j l out) (host : InCore r) (small : (catalog j).length ≤ 2^64)
    (plain : OrdinaryUses j) : Agrees (lld mode r) r j l out := by
  apply all_parts ready image host
  intro a live g
  rw [lld_query ready host g a.key a.weakUndef (plain a live)]
  exact resolves mode ready image host small live g

theorem lld_scanned (mode : GlobalValue.Mode) (ready : prepare r = .ok j)
    (image : Implements j l out) (host : InCore r) (small : (catalog j).length ≤ 2^64)
    {ws : List Keys.Work} {old : Keys.Bases} {route : Router}
    (partition : Partition ws old) (reg : Registered route (ws.map Keys.Work.shard) r j)
    (plain : ∀ k, OrdinaryName j k) :
    ScannedImage ws old route (lld mode r) r j l out := by
  apply scanned_with mode ready image host small partition reg (Comdat.surviving_ok ready)
  funext g q weak
  exact lld_query ready host g q weak (fun k _ => plain k)

end LinkReference.Batch
