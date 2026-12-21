import LinkHistoryDynamicRecords

/-! Observe a fast-linked PIE in any accepted command history. The two
executions start at their own physical entry points and can use different
provider addresses and caller displacements. -/
namespace LinkHistoryDynamic
open LinkDelta.Dynamic LinkReference.Dynamic LinkReference.Dynamic.Compare
open LinkObjects.Observed (Plan Kind)
open Relr Relr.Store Relr.Elf

def Fast (r : Record) :=
  r.route = "null" ∨ r.route = "patch" ∨ r.route = "replace"

/-- The published Rust caller comes from the most recent successful
write to this path and the actual producer program. A sparse update of
the independent tree gives a complete fresh file. Both executions use
the same nonempty ordered list of functions and return the same code. -/
theorem fast_exit {orig final : Project} {pre post : List Record}
    {r : Record} {p : Plan} {file : ByteArray} {status : Nat}
    (ok : recorded orig (pre ++ r :: post) = .ok final)
    (published : r.outcome = .published p file) (role : r.role = .entry status)
    (fast : Fast r) :
    ∃ (es : List Sample) (req : Request) (k : Kind), Transcript orig pre es ∧ r.command.request = .ok req ∧
      r.route = k.route ∧ k.warm ∧
      let s := es.foldl advance orig
      Current s r.command req ∧ Captured s r.command req r.raw ∧
      ∃ (a : Publication s req (.entry status) k p file) (old : ByteArray)
          (ws : List Write) (sparse : LinkDelta.Patch) (trace : List Code.Function),
        last orig.native req.dst es.reverse = some old ∧
        ByteStore.batch (LinkDelta.resize old file.size) ws = some file ∧
        bytes file = queue (bytes (LinkDelta.resize old file.size)) ws ∧
        sparse.run ((s.reference req.dst).getD ByteArray.empty) = some a.agree.reference ∧
        rebuild s.reference req.edit = .ok a.agree.reference ∧
        trace ≠ [] ∧ Exit.Exits a.agree.left trace status ∧
          Exit.Exits a.agree.right trace status := by
  obtain ⟨es,track,_,c,_,_,cmp⟩ := every_record ok
  rw [c.outcome,published] at cmp
  have pub : Nonempty (Publication (es.foldl advance orig) c.sample.request
      c.sample.role c.sample.kind p file) := cmp
  rw [c.role,role] at pub
  obtain ⟨a⟩ := pub
  have warm : c.sample.kind.warm := by
    rw [Fast,c.route] at fast
    revert fast
    cases c.sample.kind <;> decide
  obtain ⟨old,ws,sparse,prior,wrote,logical,repaired,_⟩ := a.both warm
  obtain ⟨trace,used,l,h⟩ := a.agree.exits
  rw [(providers orig es).2] at prior
  exact ⟨es,_,_,track,c.parsed,c.route,warm,c.current,c.files,
    a,old,ws,sparse,trace,prior,wrote,logical,repaired,a.result,used,l,h⟩

end LinkHistoryDynamic
