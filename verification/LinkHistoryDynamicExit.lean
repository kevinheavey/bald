import LinkHistoryDynamicRecords

/-! Locate a fast publication in any accepted history. The executions
use independent physical entry points, addresses and call displacements.
Their common trace is interpreted in the new scope, even on a null hit. -/
namespace LinkHistoryDynamic
open LinkDelta.Dynamic LinkReference.Dynamic LinkReference.Dynamic.Compare
open LinkObjects.Observed (Plan Kind)
open Relr Relr.Store Relr.Elf

def Fast (r : Record) :=
  r.route = "null" ∨ r.route = "patch" ∨ r.route = "replace"

/-- The previous file is the last successful publication of this path.
The two producers may have different inputs, stores and layouts. -/
structure FastPublication (orig : Project) (pre : List Record) (r : Record)
    (role : Role) (p : Plan) (file : ByteArray) where
  edits : List Sample
  request : Request
  kind : Kind
  prior : Transcript orig pre edits
  parsed : r.command.request = .ok request
  route : r.route = kind.route
  warm : kind.warm
  current : Current (edits.foldl advance orig) r.command request
  captured : Captured (edits.foldl advance orig) r.command request r.raw
  pub : Publication (edits.foldl advance orig) request role kind p file
  old : ByteArray
  stores : List Write
  patch : LinkDelta.Patch
  previous : last orig.native request.dst edits.reverse = some old
  wrote : ByteStore.batch (LinkDelta.resize old file.size) stores = some file
  bytesEq : bytes file = queue (bytes (LinkDelta.resize old file.size)) stores
  repaired : patch.run (((edits.foldl advance orig).reference request.dst).getD ByteArray.empty) =
    some pub.agree.reference
  linked : rebuild (edits.foldl advance orig).reference request.edit = .ok pub.agree.reference

variable {orig final : Project} {pre post : List Record}
  {r : Record} {p : Plan} {file : ByteArray} {status : Nat}

theorem fast_publication {view : Role} (ok : recorded orig (pre ++ r :: post) = .ok final)
    (published : r.outcome = .published p file) (role : r.role = view)
    (fast : Fast r) : Nonempty (FastPublication orig pre r view p file) := by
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
  rw [(providers orig es).2] at prior
  exact ⟨⟨es,_,_,track,c.parsed,c.route,warm,c.current,c.files,
    a,old,ws,sparse,prior,wrote,logical,repaired,a.result⟩⟩

theorem fast_exit (ok : recorded orig (pre ++ r :: post) = .ok final)
    (published : r.outcome = .published p file) (role : r.role = .entry status)
    (fast : Fast r) :
    ∃ (c : FastPublication orig pre r (.entry status) p file) (trace : List Code.Function),
      trace ≠ [] ∧ Exit.Exits c.pub.agree.left trace status ∧
      Exit.Exits c.pub.agree.right trace status := by
  obtain ⟨c⟩ := fast_publication ok published role fast
  exact ⟨c,c.pub.agree.exits⟩

/-- At least one executed route goes through an intermediate function.
Every invocation has the same ordered intermediates and final loaded
leaf on the two sides, including after arbitrary earlier lazy calls. -/
theorem fast_nested (ok : recorded orig (pre ++ r :: post) = .ok final)
    (published : r.outcome = .published p file) (role : r.role = .nested status)
    (fast : Fast r) :
    ∃ (c : FastPublication orig pre r (.nested status) p file) (trace : List Relay.Route),
      Relay.Nested trace ∧ Relay.Exits c.pub.agree.left trace status ∧
      Relay.Exits c.pub.agree.right trace status ∧
      ∀ t ∈ trace, Relay.Reached c.pub.agree.left t ∧ Relay.Reached c.pub.agree.right t := by
  obtain ⟨c⟩ := fast_publication ok published role fast
  exact ⟨c,c.pub.agree.nested⟩

/-- Even on a null hit, both executions read the same entire scalar
from the same definition at the same byte offset in the current DSOs. -/
theorem fast_read (ok : recorded orig (pre ++ r :: post) = .ok final)
    (published : r.outcome = .published p file) (role : r.role = .reading status)
    (fast : Fast r) :
    ∃ (c : FastPublication orig pre r (.reading status) p file) (trace : List Chain.Event),
      (∃ ref provider off width value, Chain.Event.load ref provider off width value ∈ trace) ∧
      trace.any Chain.Event.called ∧ Chain.Exits c.pub.agree.left trace status ∧
      Chain.Exits c.pub.agree.right trace status ∧
      ∀ e ∈ trace, Read.Seen c.pub.agree.left e ∧ Read.Seen c.pub.agree.right e := by
  obtain ⟨c⟩ := fast_publication ok published role fast
  exact ⟨c,c.pub.agree.reading⟩

/-- Each accepted fast publication, including a null hit, executes
an aliased store. Later writes can overlap it in either layout. -/
theorem fast_writes (ok : recorded orig (pre ++ r :: post) = .ok final)
    (published : r.outcome = .published p file) (role : r.role = .writing status)
    (fast : Fast r) :
    ∃ (c : FastPublication orig pre r (.writing status) p file) (trace : List Chain.Event),
      Mutation.Aliased trace ∧ trace.any Chain.Event.called ∧ trace.any Read.isRead ∧
      Mutation.SameState c.pub.agree.toAgreement trace status ∧
      ∀ e ∈ trace, Read.Seen c.pub.agree.left e ∧ Read.Seen c.pub.agree.right e := by
  obtain ⟨c⟩ := fast_publication ok published role fast
  exact ⟨c,c.pub.agree.written⟩

end LinkHistoryDynamic
