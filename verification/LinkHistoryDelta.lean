import LinkDeltaStatic
import LinkHistoryReference

/-! Run the repair policy on the very same raw commands used by
publication replay. Each command can inject arbitrary cache rows. -/
namespace LinkHistoryReference
open LinkObjects LinkPlan LinkDelta

structure Command where
  invocation : Invocation
  external : Cache := []

def repair : Repair Cache Command := fun s e => do
  let r ← request e.invocation
  Static.link s ⟨r,.runtime,e.external⟩

theorem exact_repair : Equivalent repair (fun e => fresh e.invocation) := by
  intro s e
  simp only [repair,fresh]
  cases request e.invocation with
  | error => rfl
  | ok r => exact Static.exact_link s ⟨r,.runtime,e.external⟩

theorem commands (s : LinkDelta.State Cache) (es : List Command) :
    (LinkDelta.run repair s es).1 = es.map (fun e => fresh e.invocation) ∧
    (LinkDelta.run repair s es).2.file =
      (es.map (fun e => fresh e.invocation)).foldl visible s.file :=
  history exact_repair _ _

/-- An arbitrary refusal prefix may separate two equivalent inputs.
The next success still needs no writes. -/
theorem retry {s : LinkDelta.State Cache} {failed : List Command} {e : Command}
    {b : ByteArray} (last : s.file = some b)
    (errors : ∀ f ∈ failed, ∃ msg, fresh f.invocation = .error msg)
    (same : fresh e.invocation = .ok b) :
    let prior := (LinkDelta.run repair s failed).2
    prior = s ∧ ∃ u, repair prior e = .ok u ∧ u.file = b ∧ u.patch.writes = [] := by
  have prev : (LinkDelta.run repair s failed).2 = s := failures exact_repair s [] failed errors
  dsimp only
  rw [prev]
  obtain ⟨r,decoded,linked⟩ := bind_read same
  obtain ⟨u,ok,done⟩ := Static.resume (e := ⟨r,.runtime,e.external⟩) last linked
  exact ⟨rfl,u,by simp only [repair,decoded]; exact ok,done⟩

end LinkHistoryReference
