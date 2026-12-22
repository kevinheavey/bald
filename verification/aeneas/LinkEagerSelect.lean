import LinkEagerAssignment

/-! Assign addresses with the same selector and physical identifiers
as the SIZE table. Initialize the definition before replay so unused
payload in the caller's global cannot decide a missing name. -/
open Aeneas Aeneas.Std Result LinkObjects LinkLayout LinkPlan LinkResolve
open LinkReference.Batch LinkReference.Defining LinkReference.Extracted
open bald_resolve_binding.bald_resolve_types
namespace LinkReference.Eager
set_option maxRecDepth 16384
set_option maxHeartbeats 3900000

def initial (g : Global) : Global := { g with «def» := .WeakUndef }

def selector (strict : Bool) (mode : GlobalValue.Mode) (r : Request) : SelectorFn :=
  fun j l g sym weak =>
    match sym with
    | none => ok (.resolved Binding.nullTarget)
    | some k => do
      let cur ← Defining.resolve strict r j (useSymbols r j (initial g)) k
      if cur.2.1 then ok .duplicate
      else
        let v ← convert cur.2.2.def
        deliver mode r j l k weak v

variable {r : Request} {j : Job} {k : Nat} {strict : Bool}

theorem selects (mode : GlobalValue.Mode) (l : Layout)
    (ready : prepare r = .ok j) (sound : Sound j.source.input)
    (host : Binding.InMemory r) (fits : FitsFiles j) (g : Global) (k : Nat)
    (plain : strict → OrdinaryName j k) (weak : Bool) :
    selector strict mode r j l g (some k) weak =
      expected mode r j l weak (lookup j.source.input k) := by
  obtain ⟨cur,call,no,fields⟩ :=
    replayed ready sound host (useSymbols r j (initial g)) k plain
  obtain ⟨v,cast,view⟩ := fields.selected.view rfl
  rw [selector,call,bind_ok,no,ite_eq_right (by decide),cast,bind_ok]
  refine delivered mode l weak ready fits rfl (rank := cur.2.2.rank) ?_
  rw [lookup_oracle]
  exact view

theorem stable (mode : GlobalValue.Mode) (l : Layout) (ready : prepare r = .ok j)
    (sound : Sound j.source.input) (host : Binding.InMemory r) (fits : FitsFiles j)
    (plain : strict → ∀ k, OrdinaryName j k) :
    StableTarget (selector strict mode r) j l := by
  rintro g g' ⟨_ | k,weak⟩
  · rfl
  rw [decision,decision,selects mode l ready sound host fits _ k (fun h => plain h k),
    selects mode l ready sound host fits _ k (fun h => plain h k)]

end LinkReference.Eager
