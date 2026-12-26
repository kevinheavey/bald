import LinkSharedReads
import LinkSharedJob

/-! The command leads to the link of `LinkSharedJob`, and the reference writes its output. -/
namespace LinkShared.Run
open LinkReference LinkObjects LinkPlan Relr.Elf CoreLink LinkEvaluate
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000
reach settle stagesOf readBundle Bundle from LinkReferenceStaticLink in LinkReference.StaticLink

theorem roots_ : ScriptRoots.parse Command.symbol none = .ok ({},none) := by kernel_rfl
theorem q_ : ((j1.loading.definitions.find? (·.target.isSome))) = none := by kernel_rfl
theorem c1_ : ScriptSource.combine none = .ok (none,[]) := by kernel_rfl
theorem c2_ : (j1.options.orphanPolicy.any (· != .place)) = false := by kernel_rfl
theorem c3_ : Overlay.extract none = .ok (none,[]) := by kernel_rfl
theorem c4_ : ScriptPhdr.extract none none = .ok (none,none) := by kernel_rfl
theorem c5_ : src.files.isEmpty = false := by kernel_rfl
theorem c6_ : j1.finish.icf = none := by kernel_rfl
theorem c7_ : (j1.options.archiveMode == LinkResolve.ArchiveMode.gnu) = true := by kernel_rfl
theorem c8_ : ScriptSource.pathsOf src.files = ["a.o","b.o"] := by kernel_rfl
theorem c9_ : src.scripts.toList = [] := by kernel_rfl
theorem go_sources : go j1.read files = .ok (src,none) := (go_is _ _).trans sources
theorem go_gathers : go (StaticLink.gathered src.files) files = .ok () := (go_is _ _).trans gathers
theorem go_reads : go (StateT.run (src.files.mapM (readBundle (some j1.finish) true)) {}) files = .ok (bundles,known) := (go_is _ _).trans reads
theorem planned : go (StaticLink.plan j1) files = (settle j1 src [.required [.object first,.object second]] ["a.o","b.o"] {} none {} none).bind fun x =>
    .ok {input := x.1, draft := none, overlays := [], stage := known.stage j1.finish, notes := {warnings := x.2.1, report := "", named := x.2.2, files := ["a.o","b.o"]}} := by
  unfold StaticLink.plan
  simp only [go_bind,go_lift,alright,ok_bind,q_,go_sources,go_gathers,go_pure,roots_,Option.isSome_none,Bool.false_and,Bool.and_false,Bool.false_eq_true,ite_false,ite_true,
    c1_,c2_,c3_,c4_,c5_,c6_,c7_,c8_,c9_,go_reads,noted,staged,Option.bind_some,Option.any_none,Option.toList_none,List.map_nil,List.append_nil,List.nil_append,List.isEmpty_nil,Bool.not_true,Option.map_some,Option.getD_some]
  have same : ∀ j : Command.Job, j = j1 → ∀ f : _ → ResultOf StaticLink.Plan, (settle j src [.required [.object first,.object second]] ["a.o","b.o"] {} none {} none).bind f =
      (settle j1 src [.required [.object first,.object second]] ["a.o","b.o"] {} none {} none).bind f := fun j h f => by rw [h]
  exact same _ (by kernel_rfl) _
evaluated settled : ResultOf (StaticLink.Input × List String × List Nat) := settle j1 src [.required [.object one,.object two]] ["a.o","b.o"] {} none {} none
theorem settles : settled = .ok (.inl (req,.ordinary),[],[0,1]) := by kernel_rfl
theorem interprets : go (Command.interpret args) files = .ok stateOf := by rw [go_is,← disk_is,parsed_is]; kernel_rfl
theorem job_ : stateOf.job = j1 := by kernel_rfl
theorem retains : go j1.retained files = .ok j1 := by rw [go_is,← disk_is,kept_is]; kernel_rfl
theorem prepares : go (Command.Job.freestanding j1) files = .ok ⟨.static (.image (.regular req .ordinary)),known.stage j1.finish,{warnings := [],report := "",named := [0,1],files := ["a.o","b.o"]}⟩ := by
  have k : j1.kind = .executable := by kernel_rfl
  have r : j1.finish.relocatable = false := by kernel_rfl
  have s : go (System.suits j1) files = .ok false := (go_is _ _).trans suits
  unfold Command.Job.freestanding StaticLink.prepare
  simp only [k,r,go_bind,go_lift,go_pure,s,ok_bind,planned,← one_is,← two_is,settled_is,settles,Bool.false_eq_true,ite_false]
  kernel_rfl
theorem linked : ∃ b, (Command.linkFreestanding args : Snapshot ByteArray).run files = .ok b := by
  obtain ⟨b,out⟩ := written
  refine ⟨b,?_⟩
  rw [← go_is]
  unfold Command.linkFreestanding
  simp only [go_bind,go_lift,go_pure,interprets,ok_bind,job_,retains,prepares]
  have f : Command.Planned.build ⟨.static (.image (.regular req .ordinary)),known.stage j1.finish,{warnings := [],report := "",named := [0,1],files := ["a.o","b.o"]}⟩ Command.fixedBytes = .ok ⟨b,none,none⟩ := by
    unfold Command.Planned.build
    change (Entities.link req).bind _ = _
    rw [out,ok_bind]
    unfold LinkFinish.Stage.run
    rw [quiet]
    rfl
  rw [f]
  rfl

#print axioms linked
end LinkShared.Run
