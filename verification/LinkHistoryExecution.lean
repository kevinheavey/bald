import LinkHistoryMutation
import LinkReferenceDynamicChainStartupProofs
import SystemLinkRun

/-! What two programs that ran the same way have in common, when the program itself starts and when it stops. A
variable can have several names, with different ones in each file, and all of them lead to the last value written. -/
namespace LinkHistoryStartup
open LinkReference.Dynamic LinkReference.Dynamic.Compare
open LinkHistoryDynamic
open Chain (Event Cpu Twin)
open Chain.Startup (Started before)

variable {src dst : Relr.Dynamic.Source} {files others : List Relr.Dynamic.Source} [Chain.Program src files] [Chain.Program dst others]
  {g : Loaded src files} {left : Loaded src files} {right : Loaded dst others} {es : List Event} {n fuel : Nat}

theorem entry {t : Cpu g} (h : Started g es n t) : Mutation.Applied g (before es) t := by
  obtain ⟨_,_,ran,_⟩ := h.initial
  exact ⟨(Chain.Startup.written ran).2.1,fun k => (Chain.Startup.state h k).symm⟩

/-- All aliases of *every* written byte, including earlier stores to it,
name the latest value. Either process may have bound other calls. -/
def Together (left : Loaded src files) (right : Loaded dst others) (es : List Event) (l : Cpu left) (r : Cpu right) :=
  ∀ e ∈ Chain.updates es, ∃ v,
    (∀ k ∈ e.names, Chain.stored (Chain.updates es) k = some v) ∧
      Mutation.Visible left l e v ∧ Mutation.Visible right r e v

structure Equivalent (left : Loaded src files) (right : Loaded dst others) (es : List Event) (n : Nat) : Prop where
  calls : es.any Event.called
  events : ∀ e ∈ es, Read.Seen left e ∧ Read.Seen right e
  initial : ∃ l r, Started left es n l ∧ Started right es n r ∧ Together left right (before es) l r
  final : ∃ l r, Chain.Final left es n l ∧ Chain.Final right es n r ∧ Together left right es l r
  unique : ∀ xs m, Chain.Exits left xs m ∨ Chain.Exits right xs m → xs = es ∧ m = n

theorem equivalent (t : Twin left right n fuel) : Equivalent left right t.trace n := by
  obtain ⟨called,one,two⟩ := t.exits
  obtain ⟨l,r,first,second,_⟩ := t.startup
  obtain ⟨u,v,lastL,lastR,_⟩ := t.state
  exact ⟨called,fun _ h => Read.each t h,
    ⟨l,r,first,second,Mutation.matching (entry first) (entry second)⟩,
    ⟨u,v,lastL,lastR,Mutation.matching (Mutation.applied lastL) (Mutation.applied lastR)⟩,
    fun _ _ h => h.elim (fun e => Chain.unique e one) (fun e => Chain.unique e two)⟩

end LinkHistoryStartup
