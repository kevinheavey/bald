import LinkArchiveIdle
import LinkArchiveJob

/-! The command leads to the link of `LinkArchiveJob`, and the reference writes its output. -/
namespace LinkArchive
open LinkReference LinkObjects LinkPlan Relr.Elf CoreLink LinkEvaluate
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000
reach settle stagesOf readBundle readItem edit Bundle Bundle.required Bundle.lazyRun from LinkReferenceStaticLink in LinkReference.StaticLink

theorem kept_library : (j1.finish.archive "lib.a" (.regular library)).run early = .ok (.regular library,known) := by
  have e := lib_edit
  rewrite [lib_is,memb_is] at e
  unfold LinkFinish.Options.archive
  refine edited e ?_
  have n : (String.fromUTF8? ⟨#[102,46,111]⟩).getD "member" = "f.o" := by kernel_rfl
  rewrite [n]
  have t : s!"{"lib.a"}({"f.o"})" = "lib.a(f.o)" := by kernel_rfl
  show (j1.finish.object s!"{"lib.a"}({"f.o"})" (j1.finish.excluded "lib.a") member).run early = .ok (none,known)
  rewrite [t]
  exact kept_member

theorem edit_run {α : Type} (x : LinkFinish.Edit α) (s : LinkFinish.Inputs) : StateT.run (m := Snapshot) (edit x) s = Disk.lift (x.run s) := rfl
theorem lift_run {α : Type} (x : Snapshot α) (s : LinkFinish.Inputs) : StateT.run (liftM x : StateT LinkFinish.Inputs Snapshot α) s = x >>= fun a => pure (a,s) := rfl
theorem bundled {o : LinkFinish.Options} {name : String} {flags : ScriptSource.Flags} {a b : LinkReference.Archive} {s t : LinkFinish.Inputs} {fs : Files}
    (single : flags.whole = false) (opens : go (Command.openInput name false) fs = .ok (.archive a)) (keeps : (o.archive name a).run s = .ok (b,t)) :
    go (StateT.run (readBundle (some o) true (.file name flags)) s) fs = .ok (Bundle.lazyRun [b],t) := by
  unfold readBundle readItem
  simp only [single,StateT.run_bind,lift_run,edit_run,go_bind,go_lift,go_pure,opens,ok_bind,keeps,Option.elim_some,Bool.false_eq_true,ite_false,StateT.run_pure]
theorem whole_ : (flag 1).whole = false := by kernel_rfl
theorem opens : go (Command.openInput "lib.a" false) files = .ok (.archive (.regular library)) := by rw [go_is]; kernel_rfl
theorem read_second : go (StateT.run (readBundle (some j1.finish) true (.file "lib.a" (flag 1))) early) files = .ok (Bundle.lazyRun [.regular library],known) :=
  bundled whole_ opens kept_library

theorem inputs : src.files = [.file "c.o" (flag 0),.file "lib.a" (flag 1)] := by kernel_rfl
noncomputable def bundles  := [Bundle.required [.object caller],Bundle.lazyRun [.regular library]]
theorem go_reads : go (StateT.run (src.files.mapM (readBundle (some j1.finish) true)) {}) files = .ok (bundles,known) := by
  have a := read_first
  have b := read_second
  rw [← go_is] at a
  have two : ∀ (f : ScriptSource.Argument → StateT LinkFinish.Inputs Snapshot Bundle) x y, List.mapM f [x,y] = f x >>= fun a => f y >>= fun b => pure [a,b] := fun f x y => rfl
  rw [inputs,two]
  simp only [StateT.run_bind,go_bind,a,b,ok_bind,StateT.run_pure,go_pure,bundles]

theorem staged : (stagesOf true bundles : List Sequence.Stage) = [.required [.object caller],.group [.regular library]] := by unfold bundles; rfl
theorem noted : known.note j1.finish = .ok none := by kernel_rfl
theorem sources : (j1.read : Snapshot _).run files = .ok (src,none) := by kernel_rfl
theorem alright : j1.refuse Command.loaderSettings = .ok () := by kernel_rfl
theorem gathers : (StaticLink.gathered src.files : Snapshot _).run files = .ok () := by kernel_rfl

theorem roots_ : ScriptRoots.parse Command.symbol none = .ok ({},none) := by kernel_rfl
theorem q_ : ((j1.loading.definitions.find? (·.target.isSome))) = none := by kernel_rfl
theorem c1_ : ScriptSource.combine none = .ok (none,[]) := by kernel_rfl
theorem c2_ : (j1.options.orphanPolicy.any (· != .place)) = false := by kernel_rfl
theorem c3_ : Overlay.extract none = .ok (none,[]) := by kernel_rfl
theorem c4_ : ScriptPhdr.extract none none = .ok (none,none) := by kernel_rfl
theorem c5_ : src.files.isEmpty = false := by kernel_rfl
theorem c6_ : j1.finish.icf = none := by kernel_rfl
theorem c7_ : (j1.options.archiveMode == LinkResolve.ArchiveMode.gnu) = true := by kernel_rfl
theorem c8_ : ScriptSource.pathsOf src.files = ["c.o","lib.a"] := by kernel_rfl
theorem c9_ : src.scripts.toList = [] := by kernel_rfl
theorem go_gathers : go (StaticLink.gathered src.files) files = .ok () := (go_is _ _).trans gathers
theorem planned : go (StaticLink.plan j1) files = (settle j1 src [.required [.object caller],.group [.regular library]] ["c.o","lib.a"] {} none {} none).bind fun x =>
    .ok {input := x.1, draft := none, overlays := [], stage := known.stage j1.finish, notes := {warnings := x.2.1, report := "", named := x.2.2, files := ["c.o","lib.a"]}} := by
  unfold StaticLink.plan
  simp only [go_bind,go_lift,alright,ok_bind,q_,go_sources,go_gathers,go_pure,roots_,Option.isSome_none,Bool.false_and,Bool.and_false,Bool.false_eq_true,ite_false,ite_true,
    c1_,c2_,c3_,c4_,c5_,c6_,c7_,c8_,c9_,go_reads,noted,staged,Option.bind_some,Option.any_none,Option.toList_none,List.map_nil,List.append_nil,List.nil_append,List.isEmpty_nil,Bool.not_true,Option.map_some,Option.getD_some]
  have same : ∀ j : Command.Job, j = j1 → ∀ f : _ → ResultOf StaticLink.Plan, (settle j src [.required [.object caller],.group [.regular library]] ["c.o","lib.a"] {} none {} none).bind f =
      (settle j1 src [.required [.object caller],.group [.regular library]] ["c.o","lib.a"] {} none {} none).bind f := fun j h f => by rw [h]
  exact same _ (by kernel_rfl) _

evaluated settled : ResultOf (StaticLink.Input × List String × List Nat) := settle j1 src [.required [.object obj],.group [.regular lib]] ["c.o","lib.a"] {} none {} none

theorem settles : settled = .ok (.inl (req,.ordinary),[],[0]) := by kernel_rfl
theorem interprets : go (Command.interpret args) files = .ok stateOf := by rw [go_is,← disk_is,parsed_is]; kernel_rfl
theorem job_ : stateOf.job = j1 := by kernel_rfl
theorem retains : go j1.retained files = .ok j1 := by rw [go_is,← disk_is,kept_is]; kernel_rfl

theorem prepares : go (Command.Job.freestanding j1) files = .ok ⟨.static (.image (.regular req .ordinary)),known.stage j1.finish,{warnings := [],report := "",named := [0],files := ["c.o","lib.a"]}⟩ := by
  have k : j1.kind = .executable := by kernel_rfl
  have r : j1.finish.relocatable = false := by kernel_rfl
  have s : go (System.suits j1) files = .ok false := go_suits
  unfold Command.Job.freestanding StaticLink.prepare
  simp only [k,r,go_bind,go_lift,go_pure,s,ok_bind,planned,← obj_is,← lib_is,settled_is,settles,Bool.false_eq_true,ite_false]
  kernel_rfl

theorem linked : ∃ b, (Command.linkFreestanding args : Snapshot ByteArray).run files = .ok b := by
  obtain ⟨b,out⟩ := written
  refine ⟨b,?_⟩
  rw [← go_is]
  unfold Command.linkFreestanding
  simp only [go_bind,go_lift,go_pure,interprets,ok_bind,job_,retains,prepares]
  have f : Command.Planned.build ⟨.static (.image (.regular req .ordinary)),known.stage j1.finish,{warnings := [],report := "",named := [0],files := ["c.o","lib.a"]}⟩ Command.fixedBytes = .ok ⟨b,none,none⟩ := by
    unfold Command.Planned.build
    change (Entities.link req).bind _ = _
    rw [out,ok_bind]
    unfold LinkFinish.Stage.run
    rw [quiet]
    rfl
  rw [f]
  rfl

#print axioms linked
end LinkArchive
