import LinkGuardRuntime

namespace LinkGuardRuntime
open LinkObjects LinkReference LinkHistoryNative
open LinkHistoryReference (request fresh)
open LinkObjects.Observed (Kind)

abbrev Certificate (s : State) (e : Edit) (q : Proposal) (k : Kind) (b : ByteArray) :=
  Publication (prior s) e.input.invocation q.report q.record k q.plan q.notes q.cache q.side b

inductive Step (s : State) (e : Edit) : ResultOf Change → ResultOf ByteArray → Prop where
  | refused (msg) : Step s e (.error msg) (.error msg)
  | native {q k b} (supplied : e.proposal = some q) (c : Certificate s e q k b) :
      Step s e (.ok ⟨⟨b,some (q.cache,q.side)⟩,.native k⟩) (.ok c.fresh)
  | sparse {why b p r} (miss : candidate s e = .error why)
      (wrote : p.run (base s).input = some b)
      (read : request e.input.invocation = .ok r)
      (linked : Runtime.link r = .ok b) (checked : Runtime.check r b) :
      Step s e (.ok ⟨⟨b,none⟩,.sparse why p⟩) (.ok b)

variable {s : State} {e : Edit}

/-- A successful native candidate already carries the dispatch, inputs,
physical fields, checked cache, both unwind tables and fresh link. -/
theorem accepted {u} (hit : candidate s e = .ok u) :
    Step s e (.ok u) (fresh e.input.invocation) := by
  unfold candidate at hit
  split at hit
  · rename_i q supplied
    obtain ⟨⟨⟨k,b⟩,verified⟩,_,done⟩ := bind_read hit
    cases done
    obtain ⟨c⟩ : Nonempty (Certificate s e q k b) := verified.compared
    have same : fresh e.input.invocation = .ok c.fresh := by
      simp only [fresh,c.readRequest,Bind.bind,Except.bind,c.linked]
    rw [same]
    exact .native supplied c
  · contradiction

theorem correct (s : State) (e : Edit) :
    Step s e (repair s e) (fresh e.input.invocation) := by
  unfold repair
  cases h : candidate s e with
  | ok u => exact accepted h
  | error why =>
    have eq := LinkHistoryReference.exact_repair (base s) e.input
    cases hr : LinkHistoryReference.repair (base s) e.input with
    | error msg =>
      rw [hr] at eq
      have same : fresh e.input.invocation = .error msg := eq.symm
      rw [same]
      exact .refused msg
    | ok u =>
      rw [hr] at eq
      have same : fresh e.input.invocation = .ok u.file := eq.symm
      obtain ⟨r,read,linked⟩ := bind_read same
      rw [same]
      exact .sparse h u.wrote read linked (Runtime.link_correct linked)

theorem refusal {msg} :
    repair s e = .error msg ↔ fresh e.input.invocation = .error msg := by
  have h := correct s e
  generalize repair s e = x at h ⊢
  generalize fresh e.input.invocation = y at h ⊢
  cases h <;> simp

theorem native {b data k}
    (ok : repair s e = .ok ⟨⟨b,data⟩,.native k⟩) :
    ∃ q, e.proposal = some q ∧ data = some (q.cache,q.side) ∧
      Nonempty (Certificate s e q k b) := by
  have h := correct s e
  rw [ok] at h
  generalize fresh e.input.invocation = f at h
  cases h with
  | native supplied c => exact ⟨_,supplied,rfl,⟨c⟩⟩

theorem sparse {b data why p}
    (ok : repair s e = .ok ⟨⟨b,data⟩,.sparse why p⟩) :
    data = none ∧ p.run (base s).input = some b ∧ fresh e.input.invocation = .ok b ∧
      ∃ r, request e.input.invocation = .ok r ∧ Runtime.check r b := by
  have h := correct s e
  rw [ok] at h
  generalize fresh e.input.invocation = f at h ⊢
  cases h with
  | sparse _ wrote read _ checked => exact ⟨rfl,wrote,rfl,_,read,checked⟩

end LinkGuardRuntime
