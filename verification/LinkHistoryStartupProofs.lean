import LinkHistoryClientsFailure
import LinkHistoryStartup
import LinkReferenceDynamicChainStartupProofs

/-! A program left on disk must still run with the new libraries.
Preserve the physical byte at entry separately from the byte at exit,
including all of its aliases in differently placed objects. -/
namespace LinkHistoryStartup
open LinkDelta.Dynamic (Request rebuild)
open LinkHistoryClients LinkReference.Dynamic LinkReference.Dynamic.Compare
open LinkHistoryDynamic
open LinkObjects (bind_read)
open Chain (Event Cpu)
open Chain.Startup (Started before)

structure Live (s : Directory Request) (r : Request) where
  a : ByteArray
  b : ByteArray
  left : s.files.reference r.dst = some a
  right : s.files.native r.dst = some b
  fresh : rebuild s.files.reference r.edit = .ok a
  checked : Checked r a b s.files

theorem live {s : Directory Request} {r : Request}
    (ok : Consistent policy s) (published : recipe r ∈ s.live) : Nonempty (Live s r) := by
  obtain ⟨a,b,left,right,fresh,checked⟩ := current ok published
  rw [edit] at fresh
  simp only [policy] at checked
  obtain ⟨x,_,_⟩ := bind_read checked
  exact ⟨⟨a,b,left,right,fresh,⟨x.job,x.inputs,by rw [← prepare]; exact x.first,
    by rw [← selection]; exact x.second,x.pair,x.file,x.application⟩⟩⟩

variable {j : Job} {b : ByteArray} {libs : List InputFile}
  {a : Scope.Agreement j b libs} {g : Group j b}
  {es : List Event} {n : Nat} {s : Directory Request} {r : Request}

theorem entry {t : Cpu g} (h : Started g es n t) :
    Mutation.Applied g (before es) t := by
  obtain ⟨_,_,ran,_⟩ := h.initial
  exact ⟨(Chain.Startup.written ran).2.1,fun k => (Chain.Startup.state h k).symm⟩

/-- All aliases of *every* written byte, including earlier stores to it,
name the latest value. Either process may have bound other calls. -/
def Together (a : Scope.Agreement j b libs) (es : List Event) (l : Cpu a.left) (r : Cpu a.right) :=
  ∀ e ∈ Chain.updates es, ∃ v,
    (∀ k ∈ e.names, Chain.stored (Chain.updates es) k = some v) ∧
      Mutation.Visible a.left l e v ∧ Mutation.Visible a.right r e v

structure Equivalent (a : Scope.Agreement j b libs) (es : List Event) (n : Nat) : Prop where
  calls : es.any Event.called
  events : ∀ e ∈ es, Read.Seen a.left e ∧ Read.Seen a.right e
  initial : ∃ l r, Started a.left es n l ∧ Started a.right es n r ∧ Together a (before es) l r
  final : ∃ l r, Chain.Final a.left es n l ∧ Chain.Final a.right es n r ∧ Together a es l r
  unique : ∀ xs m, Chain.Exits a.left xs m ∨ Chain.Exits a.right xs m → xs = es ∧ m = n

theorem Execution.equivalent (x : Execution a) : Equivalent a x.trace x.status := by
  have left := Chain.exits x.left
  have right := Chain.exits x.right
  obtain ⟨l,r,first,second,_⟩ := Chain.Startup.startupAgreement x.agreement
  obtain ⟨u,v,lastL,lastR,_⟩ := Chain.stateAgreement x.agreement
  exact ⟨x.called,fun _ h => ⟨Read.seen left h,Read.seen right h⟩,
    ⟨l,r,first,second,Mutation.matching (entry first) (entry second)⟩,
    ⟨u,v,lastL,lastR,Mutation.matching (Mutation.applied lastL) (Mutation.applied lastR)⟩,
    fun _ _ h => h.elim (fun e => Chain.unique e left) (fun e => Chain.unique e right)⟩

theorem Live.runs (x : Live s r) (pie : r.interp.isSome) :
    let p := x.checked.pair
    p.reference = x.a ∧ Scope.Covers p.left p.right ∧ Scope.Covers p.right p.left ∧
      ∃ es n, Equivalent p.toAgreement es n := by
  obtain ⟨l,n⟩ := x.checked.pair.bindings
  exact ⟨x.checked.file.symm,l,n,_,_,(x.checked.application pie).equivalent⟩

/-- The caller's command, both installed files and all object inputs are
unchanged. Recompute selection in each tree even when only a transitive
DSO changed, and retain valid state after unsuccessful proposals. -/
theorem future (ok : Consistent policy s) (installed : recipe r ∈ s.live)
    (pie : r.interp.isSome) {xs : List (Change Request)}
    (other : ∀ e ∈ xs, r.dst ≠ e.recipe.dst) :
    let t := LinkHistoryClients.run policy true s xs
    t = LinkHistoryClients.run policy false s xs ∧ ∃ x : Live t r,
      s.files.reference r.dst = some x.a ∧ s.files.native r.dst = some x.b ∧
      ∃ trace status, Equivalent x.checked.pair.toAgreement trace status := by
  obtain ⟨ok',eq⟩ := history ok xs
  obtain ⟨member,l,n,_⟩ := survives ok installed other
  obtain ⟨x⟩ := live ok' member
  exact ⟨eq,x,l.symm.trans x.left,n.symm.trans x.right,(x.runs pie).2.2.2⟩

run_cmd do
  for name in [``keys,``selection,``prepare,``edit,``live,``entry,``Mutation.matching,
      ``Execution.equivalent,``Live.runs,``future] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end LinkHistoryStartup
