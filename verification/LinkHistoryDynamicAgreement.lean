import LinkHistoryDynamic

/-! A prefix determines the two sets of input providers. At the next
edit compare the actual reconstructed file to a fresh link in that
scope, and relate it to the sparse writer in the other tree. -/
namespace LinkHistoryDynamic
open LinkDelta.Dynamic LinkReference.Dynamic
open LinkObjects.Observed (Kind Plan Produced)
open Relr Relr.Store
open Relr.Elf (bytes)

variable {s : Project} {r : Request} {role : Role} {k : Kind} {p : Plan} {b : ByteArray}
  (a : Publication s r role k p b)
include a

theorem Publication.dispatch :
    k.calls.answer = LinkDispatch.policy k.calls.lazyAttempt k.calls.replacement
      k.calls.verdict k.calls.mapResult ∧
    .publish ∈ k.calls.complete ∧ .rollback ∉ k.calls.runtime ∧
      k.calls.commit = [.publish,.ok,.clear,.success] := by
  have good := a.success
  have done : k.calls.runtime.getLast? = some .success := by
    cases k <;> first | rfl | contradiction
  obtain ⟨linked,noRollback,_,pub,_,commit⟩ := k.calls.success done
  exact ⟨(k.calls.producer linked).1,pub,noRollback,commit⟩

theorem Publication.result :
    rebuild s.reference r.edit = .ok a.agree.reference := by
  rw [Request.fresh_link,a.prepared]
  exact a.agree.fresh

theorem Publication.repaired :
    ∃ u : LinkDelta.Update (old s.reference r.edit),
      update s.reference r.edit = .ok u ∧ u.file = a.agree.reference ∧
      u.patch.run ((s.reference r.dst).getD ByteArray.empty) = some a.agree.reference ∧
      (plan a.job).build = some a.agree.reference ∧
      (∃ c, audit a.job a.agree.reference = .ok c) ∧
      (u.patch.writes = [] ↔
        a.agree.reference = LinkDelta.resize (old s.reference r.edit).input (plan a.job).size) := by
  obtain ⟨u,ok,eq,wrote,t,read,built,cert,noStores⟩ := installed _ _ a.result
  simp only [Request.edit,a.prepared,Except.map] at read
  cases read
  exact ⟨u,ok,eq,wrote,built,cert,noStores⟩

/-- The two producers start with the previous bytes of the same path
in their respective trees, even when the last edit updated a different
output. They may use unrelated write boundaries, addresses and sizes. -/
theorem Publication.both (fast : k.warm) :
    ∃ (before : ByteArray) (ws : List Write) (extra : LinkDelta.Patch),
      s.native r.dst = some before ∧
      ByteStore.batch (LinkDelta.resize before b.size) ws = some b ∧
      bytes b = queue (bytes (LinkDelta.resize before b.size)) ws ∧
      extra.run ((s.reference r.dst).getD ByteArray.empty) = some a.agree.reference ∧
      Compare.Scope.Covers a.agree.left a.agree.right ∧
      Compare.Scope.Covers a.agree.right a.agree.left := by
  obtain ⟨before,ws,prev,_,stores,image⟩ := a.produced.fast fast
  obtain ⟨u,_,_,write,_⟩ := a.repaired
  exact ⟨before,ws,u.patch,prev,stores,image,write,a.agree.bindings⟩

omit a

/-- Read the last native publication of a path, skipping other outputs
and every refusal. -/
def last (orig : Files) (key : Nat) : List Sample → Option ByteArray
  | [] => orig key
  | e :: es =>
    match e.outcome with
    | .published _ file => if key = e.request.dst then some file else last orig key es
    | .refused .. => last orig key es

theorem providers (orig : Project) (es : List Sample) :
    (es.foldl advance orig).reference =
      (execute rebuild orig.reference (es.map (·.request.edit))).2 ∧
    ∀ key, (es.foldl advance orig).native key = last orig.native key es.reverse := by
  constructor
  · induction es generalizing orig with
    | nil => rfl
    | cons e es ih =>
      rw [List.foldl_cons,ih,List.map_cons,execute]
      simp only [advance,writers,Request.edit]
  intro key
  suffices ∀ xs : List Sample,
      (xs.reverse.foldl advance orig).native key = last orig.native key xs from by
    simpa only [List.reverse_reverse] using this es.reverse
  intro xs
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    rw [List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil,last,advance]
    cases e.outcome <;> simp only [install,ih]

def Compared (s : Project) (e : Sample) : Prop :=
  e.calls = events e.kind ∧
  match e.outcome with
  | .published plan b => Nonempty (Publication s e.request e.role e.kind plan b)
  | .refused before after =>
    e.kind.success = false ∧ .rollback ∈ e.kind.calls.runtime ∧
    before = after ∧ s.native e.request.dst = some before ∧
    advance s e = s ∧
    ∃ msg, rebuild s.reference e.request.edit = .error msg ∧
      update s.reference e.request.edit = .error msg

theorem Verified.compared {e : Sample} (verified : Verified s e) : Compared s e := by
  cases verified with
  | publication trace publication => exact ⟨trace,⟨publication⟩⟩
  | @refusal r role k calls b msg trace err prev refused =>
    obtain ⟨failed,same⟩ := LinkDelta.Dynamic.failure _ _ refused
    refine ⟨trace,err,?_,rfl,prev,?_,msg,refused,failed⟩
    · change .rollback ∈ k.calls.runtime
      cases k <;> first | contradiction | decide
    · exact congrArg (fun f => Project.mk f s.native) same

theorem every_edit {orig final : Project} {pre post : List Sample} {e : Sample}
    (ok : replay orig (pre ++ e :: post) = .ok final) :
    Compared (pre.foldl advance orig) e :=
  (at_edit ok).compared

end LinkHistoryDynamic
