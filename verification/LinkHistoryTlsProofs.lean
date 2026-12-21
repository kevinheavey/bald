import LinkHistoryTls
import LinkHistoryTlsMemory
import Lean

/-! Read every accepted publication and refusal at its actual position,
including repeated commands against different provider snapshots. -/
namespace LinkHistoryTls
open LinkDelta.Dynamic
open LinkHistoryDynamic (Project Record Outcome)
open Relr Relr.Elf Relr.Store
open LinkObjects.Observed (Plan Kind)

variable {s : Project} {r : Record} {c : Command s r} {p : Plan} {b : ByteArray}
  {initial final : Project} {pre post : List Record}

theorem Publication.result (a : Publication c p b) :
    rebuild s.reference c.edit = .ok a.reference := by
  simp only [rebuild,LinkDelta.Dynamic.fresh,a.prepared]
  exact a.linked

theorem Publication.repaired (a : Publication c p b) :
    ∃ u, update s.reference c.edit = .ok u ∧ u.file = a.reference ∧
      u.patch.run ((s.reference c.request.dst).getD ByteArray.empty) = some a.reference ∧
      a.fresh.layout.build = some a.reference ∧ (∃ cert, a.fresh.check a.reference = .ok cert) ∧
      (u.patch.writes = [] ↔
        a.reference = LinkDelta.resize (old s.reference c.edit).input a.fresh.layout.size) := by
  obtain ⟨u,ok,eq,wrote,t,read,built,cert,noStores⟩ := installed _ _ a.result
  rw [a.prepared] at read
  cases read
  exact ⟨u,ok,eq,wrote,built,cert,noStores⟩

theorem at_edit (ok : replay initial (pre ++ r :: post) = .ok final) :
    ∃ s, replay initial pre = .ok s ∧ ∃ a, verify s r = .ok a ∧ replay a.next post = .ok final := by
  induction pre generalizing initial with
  | nil =>
    rw [List.nil_append,replay] at ok
    obtain ⟨a,checked,tail⟩ := LinkObjects.bind_read ok
    exact ⟨initial,rfl,a,checked,tail⟩
  | cons x xs ih =>
    rw [List.cons_append,replay] at ok
    obtain ⟨a,read,tail⟩ := LinkObjects.bind_read ok
    obtain ⟨state,ran,rest⟩ := ih tail
    refine ⟨state,?_,rest⟩
    rw [replay,read]
    exact ran

theorem rollback {before after : ByteArray}
    (ok : replay initial (pre ++ r :: post) = .ok final) (no : r.outcome = .refused before after) :
    ∃ s, replay initial pre = .ok s ∧ replay s post = .ok final ∧
      ∃ c : Command s r, .rollback ∈ c.kind.calls.runtime ∧
        s.native c.request.dst = some before ∧ before = after ∧
        ∃ msg, rebuild s.reference c.edit = .error msg ∧ update s.reference c.edit = .error msg := by
  obtain ⟨state,ran,a,_,tail⟩ := at_edit ok
  have v := a.validated
  rw [no] at v
  obtain ⟨err,prior,eq,msg,fail⟩ := (show PLift (Refusal a.command before after) from v).down
  rw [Checked.next,no] at tail
  refine ⟨state,ran,tail,a.command,?_,prior,eq,msg,fail,(failure _ _ fail).1⟩
  revert err
  cases a.command.kind <;> decide

theorem publication (ok : replay initial (pre ++ r :: post) = .ok final)
    (seen : r.outcome = .published p b) :
    ∃ s, replay initial pre = .ok s ∧
      ∃ c : Command s r, ∃ a : Publication c p b,
        replay ⟨install s.reference c.request.dst a.reference,install s.native c.request.dst b⟩ post =
          .ok final ∧ c.kind.calls.answer = LinkDispatch.policy c.kind.calls.lazyAttempt
            c.kind.calls.replacement c.kind.calls.verdict c.kind.calls.mapResult ∧
          c.kind.calls.commit = [.publish,.ok,.clear,.success] := by
  obtain ⟨state,ran,z,_,tail⟩ := at_edit ok
  have v := z.validated
  rw [seen] at v
  have a : Publication z.command p b := v
  rw [Checked.next,seen,writers,a.result] at tail
  have good := a.success
  have done : z.command.kind.calls.runtime.getLast? = some .success := by
    revert good
    cases z.command.kind <;> decide
  obtain ⟨linked,_,_,_,_,commit⟩ := z.command.kind.calls.success done
  exact ⟨state,ran,z.command,a,tail,(z.command.kind.calls.producer linked).1,commit⟩

/-- A fast TLS edit has two executable store programs with the same
output path in their respective trees. Its agreement carries either
the complete exposed template or the selected provider byte at every
actual GD, IE or TLSDESC operand. -/
theorem fast (ok : replay initial (pre ++ r :: post) = .ok final)
    (seen : r.outcome = .published p b)
    (warm : r.route = "null" ∨ r.route = "patch" ∨ r.route = "replace") :
    ∃ s, replay initial pre = .ok s ∧
      ∃ c : Command s r, ∃ a : Publication c p b, c.kind.warm ∧
        ∃ old ws, ∃ patch : LinkDelta.Patch, s.native c.request.dst = some old ∧
          ByteStore.batch (LinkDelta.resize old b.size) ws = some b ∧
          bytes b = queue (bytes (LinkDelta.resize old b.size)) ws ∧
          patch.run ((s.reference c.request.dst).getD ByteArray.empty) = some a.reference ∧
          rebuild s.reference c.edit = .ok a.reference ∧
          Nonempty (Agreement b a.reference a.fresh a.native) := by
  obtain ⟨state,ran,c,a,_⟩ := publication ok seen
  have fast : c.kind.warm := by
    rw [c.route] at warm
    revert warm
    cases c.kind <;> decide
  obtain ⟨old,ws,prior,_,wrote,same⟩ := a.produced.fast fast
  obtain ⟨u,_,_,installed,_⟩ := a.repaired
  exact ⟨state,ran,c,a,fast,old,ws,u.patch,prior,wrote,same,installed,a.result,⟨a.agreement⟩⟩

run_cmd do
  for name in [``Same.definition,``Same.initial,``Same.isolated,``Consumers.access,
      ``memory_eq,``Consumers.values,``rollback,
      ``publication,``fast,``Publication.repaired] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end LinkHistoryTls
