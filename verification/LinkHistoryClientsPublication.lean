import LinkHistoryClientsRuntime
import LinkHistoryClientsDriver
import LinkHistoryLookupProofs

/-! Connect the registered consumers to concrete runtime comparisons.
An accepted proposal keeps all older recipes except the one it replaces.
If the native linker itself refuses, check the prior bytes and the
independent reference failure before continuing. -/
namespace LinkHistoryClients.Elf
open LinkDelta.Dynamic LinkReference.Dynamic LinkReference.Dynamic.RuntimeCompare
open LinkObjects (bind_read)
open LinkObjects.Observed (Plan Produced)

private theorem notLeaf {s : Source} {l : Inputs} {j : Job}
    (eq : prepare s l = .ok (.functions j)) : s.mode = .functions := by
  cases h : s.mode with
  | functions => rfl
  | library =>
    simp only [prepare,h] at eq
    obtain ⟨⟨_,_⟩,_,bad⟩ := bind_read eq
    cases bad
  | language | startup =>
    simp only [prepare,h] at eq
    obtain ⟨_,_,bad⟩ := bind_read eq
    cases bad

variable {s t : Directory Source} {c : Client} {e : Entry}

theorem Live.application (v : Live s c) (app : c.job.mode ≠ .functions) :
    ∃ x, v.task.subject = some x ∧ Nonempty (Runtime x v.l v.r v.a v.b) := by
  have built := v.computed
  have read := v.checked
  generalize v.task = task at *
  cases read with
  | leaf => exact False.elim (app (notLeaf built))
  | app exact cert => exact ⟨_,exact,⟨cert⟩⟩

theorem published {d : Driver s.files e} {plan : Plan}
    (ok : Consistent policy s) (accepted : d.stage plan = .ok t) :
    Consistent policy t ∧ (e.client d.request) ∈ t.live ∧
    ∃ a b, t.files.reference e.dst = some a ∧ t.files.native e.dst = some b ∧
      Produced (s.files.native e.dst) d.kind plan b ∧
      rebuild s.files.reference ((e.client d.request).edit policy) = .ok a := by
  obtain ⟨next,a,b,rfl,h,g⟩ := LinkHistoryClients.installed ok accepted
  exact ⟨next,List.mem_cons_self,a,b,by simp [put,Driver.change,Entry.client,install],
    by simp [put,Driver.change,Entry.client,install],h,g⟩

/-- No assumption about the results of subsequent proposals. A failure
keeps both prior directories. Every committed replacement is reflected
in the current application scope, even with no further client command. -/
theorem future {d : Driver s.files e} {plan : Plan} (ok : Consistent policy s)
    (accepted : d.stage plan = .ok t) (app : e.mode ≠ .functions)
    {xs : List (Change Source)} (other : ∀ x ∈ xs, e.dst ≠ x.recipe.dst) :
    ∃ v : Live (run policy true t xs) (e.client d.request),
      t.files.reference e.dst = some v.a ∧ t.files.native e.dst = some v.b ∧
      ∃ x, v.task.subject = some x ∧ Nonempty (Runtime x v.l v.r v.a v.b) := by
  obtain ⟨next,member,_⟩ := published ok accepted
  obtain ⟨v,l,r⟩ := incumbent next member other
  exact ⟨v,l,r,v.application app⟩

theorem rollback {d : Driver s.files e} {before after}
    (bad : Rollback d before after) :
    advance policy true s (d.change .unchanged) = s ∧
      s.files.native e.dst = some after ∧
      ∃ why, update s.files.reference ((e.client d.request).edit policy) = .error why := by
  obtain ⟨kind,prior,rfl,why,failed⟩ := bad
  refine ⟨?_,prior,why,(LinkDelta.Dynamic.failure _ _ failed).1⟩
  have missing : Plan.apply (s.files.native e.dst) d.kind .unchanged =
      .error "missing predecessor or mismatched repair plan" := by
    rw [prior]
    revert kind
    cases d.kind <;> intro h <;> first | rfl | contradiction
  unfold advance candidate
  simp only [Driver.change,Entry.client,missing]
  rfl

def registered (s : Directory Source) (dst : Nat) :=
  ∃ c ∈ s.live, c.dst = dst ∧ c.job.mode ≠ .startup

open LinkHistoryLookup in
theorem signed (xs : List (Change Source)) {dst}
    (reg : registered (run policy true empty xs) dst) :
    let state := run policy true empty xs
    Signed state.files.reference state.files.native dst := by
  obtain ⟨_,mem,rfl,lib⟩ := reg
  obtain ⟨v⟩ := live (history (p := policy) (s := empty) (by simp [Consistent,empty]) xs).1 mem
  exact ⟨v.a,v.b,v.first,v.second,v.interface lib⟩

open LinkHistoryLookup in
/-- A consumer may query any subset in any order. Its own source,
requests and result need not appear in the history. -/
theorem consumers (xs : List (Change Source)) (ks : List LinkHistoryLookup.Position)
    (reg : ∀ k ∈ ks, registered (run policy true empty xs) k.path) :
    let state := run policy true empty xs
    Nonempty (Context state.files.reference state.files.native ks) :=
  scope (fun k h => (signed xs (reg k h)).available)

open LinkHistoryLookup in
theorem modules (xs : List (Change Source)) (ks : List Allocation)
    (reg : ∀ k ∈ ks, registered (run policy true empty xs) k.path) :
    let state := run policy true empty xs
    Nonempty (Storage state.files.reference state.files.native ks) :=
  allocate (fun k h => signed xs (reg k h))

open LinkHistoryLookup Relr.Dynamic in
theorem chooseAfter (xs : List (Change Source)) (ks : List LinkHistoryLookup.Position)
    (reg : ∀ k ∈ ks, registered (run policy true empty xs) k.path)
    {ls rs : List Mixed.Image}
    (l : Placed (run policy true empty xs).files.reference LinkHistoryLookup.Position.reference ks ls)
    (r : Placed (run policy true empty xs).files.native LinkHistoryLookup.Position.native ks rs)
    (names : (ls.map (·.dir.soname)).Nodup) (dw : Bool) {u v : Symbol} (ref : erase u = erase v) :
    decision dw (Runtime.entries ls) u = decision dw (Runtime.entries rs) v := by
  obtain ⟨ctx⟩ := consumers xs ks reg
  rw [l.unique ctx.first] at names ⊢
  rw [r.unique ctx.second]
  exact ctx.typed (fun k h => signed xs (reg k h)) names dw ref

run_cmd do
  for name in [``Driver.suppliers,``Live.application,``published,``future,``rollback,
      ``signed,``consumers,``modules,``chooseAfter] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end LinkHistoryClients.Elf
