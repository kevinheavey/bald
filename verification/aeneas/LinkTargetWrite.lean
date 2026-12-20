import LinkTargetSource
import LinkFreshRefines

/-! Connect the translated resolver to the translated writer. Both the
fresh projection and the replacement writer receive the resolver's own
result, including the weak flag and the two independent operands. -/
open Aeneas Aeneas.Std Result
open LinkPlan LinkResolve LinkLayout LinkObjects
open LinkRepair.Extracted LinkReference.Extracted

namespace LinkReference.Binding
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

abbrev Outcome := Except bald_elf_replace_resolve.TargetError LinkRepair.Extracted.Reply

def execute (q : Query) (s : Sym) (u : Use) : Result Outcome := do
  let actual ← q.run s
  match actual with
  | .Err e => ok (.error e)
  | .Ok t =>
    let answer ← bald_elf_replace_reloc.apply u.buffer u.base u.exec
      (code u.kind,u.offset,u.addend) (exportTarget t) u.context
    ok (.ok answer)

theorem write_both {q : Query} {s : Sym} {l : Layout} {d : Option Defn}
    (src : Source q s l d) (u : Use) (ordinary : u.kind ≠ .literal)
    (fixed : u.context.pie = false) (mode : u.kind = .size32 → u.context.lld = false)
    (i : Std.Usize) (idx : i.val = u.offset.val) (small : u.buffer.val.length + 8 ≤ Std.Usize.max)
    {w : Relr.Store.Write} (field : u.operand.encode ((d.map (targetFor l u.kind)).getD 0) = some w) :
    ∃ t out, q.run s = ok (.Ok t) ∧
      execute q s u = ok (.ok (.Ok none,out)) ∧
      Fresh.project u.kind u.buffer i u.base u.offset (exportTarget t) u.addend = ok (some out) ∧
      out.val.map UScalar.val = (u.buffer.val.take i.val).map UScalar.val ++ w.bytes ++
        (u.buffer.val.drop (i.val + w.bytes.length)).map UScalar.val := by
  obtain ⟨t,run,weak,plain,value⟩ := selected_value src u.kind
  rw [← value] at field
  obtain ⟨out,applied,action,frame⟩ :=
    Fresh.write_target (exportTarget t) weak plain u ordinary fixed mode i idx small field
  refine ⟨t,out,run,?_,action,frame⟩
  simp [execute,run,applied]

/-- Rejection produces no writer call. -/
theorem declined {q : Query} {s : Sym} {err} (refusal : q.run s = ok (.Err err)) (u : Use) :
    execute q s u = ok (.error err) := by rw [execute,refusal,bind_ok]

end LinkReference.Binding
