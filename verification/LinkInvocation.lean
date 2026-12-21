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

structure CommandRecord where
  invocation : Invocation
  seen : Seen
  external : Cache

def CommandRecord.decode (r : CommandRecord) : ResultOf Attempt := do
  let cmd ← LinkConfig.parse r.invocation.args
  let source ← r.invocation.inputs cmd
  return ⟨source,r.seen,r.external⟩

/-- A refusal cannot establish a new baseline for subsequent refusals. -/
def latest (last : Option ByteArray) (r : CommandRecord) : Option ByteArray :=
  match r.seen with
  | .published file | .forwarded file => some file
  | .rejected .. => last

def follows (last : Option ByteArray) (seen : Seen) : ResultOf Unit := do
  if let .rejected before _ := seen then
    need (decide (last.map ByteArray.data = some before.data))
      "rejection does not follow the last publication"

def replayCommands : Cache → Option ByteArray → List CommandRecord → ResultOf Cache
  | c, _, [] => .ok c
  | c, last, r::rs => do
    follows last r.seen
    let a ← r.decode
    let next ← accept c a
    replayCommands next.1 (latest last r) rs

private theorem bind_ok {α β : Type} {x : ResultOf α} {f : α → ResultOf β} {y : β}
    (h : (x >>= f) = .ok y) : ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x with
  | error => contradiction
  | ok a => exact ⟨a,rfl,h⟩

/-- Every accepted revision certifies the files named by the captured
command, including rejections. parse_exact rules out ignored arguments. -/
theorem from_commands {initial final : Cache} {last : Option ByteArray} {rs : List CommandRecord}
    (ok : replayCommands initial last rs = .ok final) :
    ∀ r ∈ rs, ∃ cmd i, cmd.argv = r.invocation.args ∧
      r.invocation.inputs cmd = .ok i ∧ Certified ⟨i,r.seen,r.external⟩ := by
  induction rs generalizing initial last with
  | nil => simp
  | cons r rs ih =>
    rw [replayCommands] at ok
    obtain ⟨_,_,more⟩ := bind_ok ok
    obtain ⟨a,decoded,rest⟩ := bind_ok more
    obtain ⟨next,accepted,tail⟩ := bind_ok rest
    refine List.forall_mem_cons.mpr ⟨?_, ih tail⟩
    unfold CommandRecord.decode at decoded
    obtain ⟨cmd,parsed,rest⟩ := bind_ok decoded
    obtain ⟨i,read,eq⟩ := bind_ok rest
    change Except.ok _ = Except.ok a at eq
    cases eq
    exact ⟨cmd,i,LinkConfig.parse_exact parsed,read,accept_sound accepted⟩

/-- For a refusal anywhere in an accepted history, both snapshots equal
the last published file, even after any number of consecutive failures. -/
theorem rejection_preserves {initial final : Cache} {last : Option ByteArray}
    {pre post : List CommandRecord} {r : CommandRecord} {before after : ByteArray}
    (ok : replayCommands initial last (pre ++ r :: post) = .ok final)
    (event : r.seen = .rejected before after) :
    pre.foldl latest last = some before ∧ before = after := by
  induction pre generalizing initial last with
  | nil =>
    obtain ⟨_,_,_,_,cert⟩ := from_commands ok r (by simp)
    rw [Certified,event] at cert
    rw [List.nil_append,replayCommands] at ok
    obtain ⟨u,linked,_⟩ := bind_ok ok
    rw [event] at linked
    refine ⟨?_,cert.1⟩
    cases last with
    | none => simp [follows,need] at linked
    | some b =>
      by_cases eq : b.data = before.data
      · exact congrArg (fun data => some (ByteArray.mk data)) eq
      · simp [follows,need,eq] at linked
  | cons p pre ih =>
    rw [List.cons_append,replayCommands] at ok
    obtain ⟨_,_,more⟩ := bind_ok ok
    obtain ⟨_,_,rest⟩ := bind_ok more
    obtain ⟨_,_,tail⟩ := bind_ok rest
    exact ih tail

end LinkObjects
