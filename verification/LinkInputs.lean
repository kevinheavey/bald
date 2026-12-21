import LinkInvocation

/-! Compare the actual arguments and expanded Rust units with the static
command reader. Each regular object and lazy member supplies its full
bytes. This comparison uses neither the output file nor input hashes. -/
namespace LinkInputs
open LinkObjects

structure Report where
  regular : List String
  archive : Option String
  script : Option String
  source : Inputs

private instance : DecidableEq ByteArray := fun x y =>
  if h : x.data = y.data then isTrue (congrArg ByteArray.mk h)
  else isFalse (fun e => h (congrArg ByteArray.data e))

def check (v : Invocation) (r : Report) : ResultOf Unit := do
  let cmd ← LinkConfig.parse v.args
  let i ← v.inputs cmd
  if cmd.regular = r.regular ∧ cmd.archive = r.archive ∧ cmd.script = r.script ∧
      i.regular = r.source.regular ∧ i.archive = r.source.archive ∧
      i.gc = r.source.gc ∧ i.setting = r.source.setting then
    return ()
  else
    throw "Rust input expansion differs from invocation"

/-- A passing projection supplies the exact source used by the history
certificate, including all archive members before demand selection. -/
theorem exact_source {v : Invocation} {r : Report} (ok : check v r = .ok ()) :
    ∃ cmd, LinkConfig.parse v.args = .ok cmd ∧ cmd.argv = v.args ∧
      cmd.regular = r.regular ∧ cmd.archive = r.archive ∧ cmd.script = r.script ∧
      v.inputs cmd = .ok r.source := by
  unfold check at ok
  cases h : LinkConfig.parse v.args with
  | error e => simp [h,Bind.bind,Except.bind] at ok
  | ok cmd =>
    cases read : v.inputs cmd with
    | error e => simp [h,read,Bind.bind,Except.bind] at ok
    | ok i =>
      simp only [h,read,Bind.bind,Except.bind] at ok
      split at ok
      · rename_i same
        obtain ⟨reg,arc,sc,obj,mem,gc,val⟩ := same
        refine ⟨cmd,rfl,LinkConfig.parse_exact h,reg,arc,sc,?_⟩
        have eq : i = r.source := by
          change Inputs.mk _ _ _ _ = Inputs.mk _ _ _ _
          exact Inputs.mk.injEq .. |>.mpr ⟨obj,mem,gc,val⟩
        exact read.trans (congrArg Except.ok eq)
      · contradiction

theorem certified {v : Invocation} {r : Report} {c extra : LinkPlan.Cache}
    {seen : Seen} {a result} (ok : check v r = .ok ())
    (decode : CommandRecord.decode ⟨v,seen,extra⟩ = .ok a)
    (accepted : accept c a = .ok result) : Certified ⟨r.source,seen,extra⟩ := by
  obtain ⟨cmd,h,_,_,_,_,read⟩ := exact_source ok
  simp [CommandRecord.decode,h,read,Bind.bind,Except.bind,pure,Except.pure] at decode
  rw [decode]
  exact accept_sound accepted

end LinkInputs
