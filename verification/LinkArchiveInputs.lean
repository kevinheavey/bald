import LinkArchiveReads

/-! The finishing stage leaves both files as they are. -/
namespace LinkArchive
open LinkReference LinkObjects LinkPlan Relr.Elf CoreLink LinkEvaluate
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000
reach settle stagesOf readBundle readItem edit Bundle Bundle.required Bundle.lazyRun from LinkReferenceStaticLink in LinkReference.StaticLink

theorem edited {a : LinkReference.Archive} {i : LinkEdit.Archives.Index} {n : Nat} {l b : ByteArray} {change : String → ByteArray → LinkFinish.Edit (Option ByteArray)} {s t : LinkFinish.Inputs}
    (read : LinkEdit.Archives.read a = .ok (i,#[⟨n,l,b⟩])) (keeps : (change ((String.fromUTF8? l).getD "member") b).run s = .ok (none,t)) :
    (LinkEdit.Archives.edit a change).run s = .ok (a,t) := by
  unfold LinkEdit.Archives.edit
  rw [read]
  simp only [StateT.run] at keeps
  simp [keeps,StateT.run,StateT.bind,bind,Except.bind,pure,StateT.pure,Except.pure]
@[cbv_eval] theorem lib_edit : LinkEdit.Archives.read (.regular lib) = .ok (some [⟨78,key [102]⟩],#[⟨78,⟨#[102,46,111]⟩,memb⟩]) := by cbv

def state (r : ResultOf (Option ByteArray × LinkFinish.Inputs)) : LinkFinish.Inputs := match r with | .ok x => x.2 | .error _ => {}
noncomputable def early : LinkFinish.Inputs := match ((readBundle (some j1.finish) true (.file "c.o" (flag 0))).run {} : Snapshot _).run files with | .ok x => x.2 | .error _ => {}
theorem read_first : ((readBundle (some j1.finish) true (.file "c.o" (flag 0))).run {} : Snapshot _).run files = .ok (Bundle.required [.object caller],early) := by kernel_rfl
noncomputable def known : LinkFinish.Inputs := state ((j1.finish.object "lib.a(f.o)" (j1.finish.excluded "lib.a") member).run early)
theorem kept_member : (j1.finish.object "lib.a(f.o)" (j1.finish.excluded "lib.a") member).run early = .ok (none,known) := by kernel_rfl

end LinkArchive
