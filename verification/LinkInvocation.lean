import LinkAr
import LinkConfig
import LinkCertificate

namespace LinkObjects
open LinkPlan Relr.Elf

/-- Files in a revision are addressed by the names in its captured command.
No archive order, GC decision or evaluated assignment is supplied separately. -/
structure Invocation where
  args : List String
  file : String → ResultOf ByteArray

def Invocation.inputs (v : Invocation) (cmd : LinkConfig.Command) : ResultOf Inputs := do
  let reg ← cmd.regular.mapM v.file
  let archive ← match cmd.archive with
    | none => pure []
    | some name => do archiveMembers (← v.file name) reg.length
  let script ← cmd.script.mapM v.file
  let value ← cmd.resolve script
  return ⟨reg,archive,cmd.gc,value⟩

structure Record where
  invocation : Invocation
  seen : Seen
  external : Cache

def Record.decode (r : Record) : ResultOf Attempt := do
  let cmd ← LinkConfig.parse r.invocation.args
  let source ← r.invocation.inputs cmd
  return ⟨source,r.seen,r.external⟩

def replayCommands : Cache → List Record → ResultOf Cache
  | c, [] => .ok c
  | c, r::rs => do
    let a ← r.decode
    let next ← accept c a
    replayCommands next.1 rs

private theorem bind_ok {α β : Type} {x : ResultOf α} {f : α → ResultOf β} {y : β}
    (h : (x >>= f) = .ok y) : ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x with
  | error => contradiction
  | ok a => exact ⟨a,rfl,h⟩

/-- Every accepted revision certifies the files named by the captured
command, including rejections. parse_exact rules out ignored arguments. -/
theorem from_commands {initial final : Cache} {rs : List Record}
    (ok : replayCommands initial rs = .ok final) :
    ∀ r ∈ rs, ∃ cmd i, cmd.argv = r.invocation.args ∧
      r.invocation.inputs cmd = .ok i ∧ Certified ⟨i,r.seen,r.external⟩ := by
  induction rs generalizing initial with
  | nil => simp
  | cons r rs ih =>
    rw [replayCommands] at ok
    obtain ⟨a,decoded,rest⟩ := bind_ok ok
    obtain ⟨next,accepted,tail⟩ := bind_ok rest
    refine List.forall_mem_cons.mpr ⟨?_, ih tail⟩
    unfold Record.decode at decoded
    obtain ⟨cmd,parsed,rest⟩ := bind_ok decoded
    obtain ⟨i,read,eq⟩ := bind_ok rest
    change Except.ok _ = Except.ok a at eq
    cases eq
    exact ⟨cmd,i,LinkConfig.parse_exact parsed,read,accept_sound accepted⟩

end LinkObjects
