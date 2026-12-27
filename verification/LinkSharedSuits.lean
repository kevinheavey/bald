import LinkSharedCommand

/-! The reference keeps this link in its freestanding stages. -/
namespace LinkShared.Run
open LinkReference LinkObjects LinkPlan Relr.Elf CoreLink LinkEvaluate
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000
reach objects odd unnamed framed wanting unsupported general from LinkReferenceSystem in LinkReference.System

def st (r : ResultOf (ScriptSource.State × Option String)) : ScriptSource.State := match r with | .ok s => s.1 | .error _ => {}
-- Keep the directory strings in normal form for LinkSharedPlan. The kernel
-- checks the complete state against the command, including both file flags.
noncomputable def src : ScriptSource.State where
  dirs := ["/usr/local/lib/x86_64-linux-gnu", "/lib/x86_64-linux-gnu", "/usr/lib/x86_64-linux-gnu",
    "/usr/lib/x86_64-linux-gnu64", "/usr/local/lib64", "/lib64", "/usr/lib64", "/usr/local/lib", "/lib", "/usr/lib",
    "/usr/x86_64-linux-gnu/lib64", "/usr/x86_64-linux-gnu/lib"]
  inputs := #[.file "a.o" {static := true}, .file "b.o" {static := true}]

private theorem read_src : (j1.read : Snapshot _).run files = .ok (src,none) := by kernel_rfl

theorem src_is : st ((j1.read : Snapshot _).run files) = src := congrArg st read_src
theorem objects_first : go (objects "a.o") files = .ok [first] := by rw [go_is]; kernel_rfl
theorem objects_second : go (objects "b.o") files = .ok [second] := by rw [go_is]; kernel_rfl
noncomputable def flag (i : Nat) : ScriptSource.Flags := (((ScriptSource.filesOf src.files)[i]?).map Prod.snd).getD {}
theorem suits : ((System.suits j1 : Snapshot Bool).run files) = .ok false := by
  have r0 : go j1.read files = .ok (src,none) := (go_is _ _).trans read_src
  have r1 : go (Disk.read "a.o") files = .ok first := by rw [go_is]; kernel_rfl
  have r2 : go (Disk.read "b.o") files = .ok second := by rw [go_is]; kernel_rfl
  have ps : ScriptSource.filesOf src.files = [("a.o",flag 0),("b.o",flag 1)] := by kernel_rfl
  have a1 : (j1.finish.relocatable || (j1.refuse unsupported).toOption.isNone) = false := by kernel_rfl
  have a2 : j1.options.orphanPolicy.any (· != .place) = false := by kernel_rfl
  have a3 : ((j1.refuse Command.loaderSettings).toOption.isNone || j1.loading.definitions.any (·.target.isSome)) = false := by kernel_rfl
  have a4 : (j1.finish.buildId.any (·.size % 4 != 0) || j1.gc && j1.loading.keepExported) = false := by kernel_rfl
  have g : (j1.options.flavor == some .lld) = false := by kernel_rfl
  have m1 : [first].partition (fun b => SystemLink.Machine.ofFile b == some .x86) = ([first],[]) := by kernel_rfl
  have m2 : [second].partition (fun b => SystemLink.Machine.ofFile b == some .x86) = ([second],[]) := by kernel_rfl
  have u1 : (Pic.usesGot first || StaticLower.needed [first] true) = false := by rw [← one_is]; cbv
  have u2 : (Pic.usesGot second || StaticLower.needed [second] true) = false := by rw [← two_is]; cbv
  have names : (odd false [first,second] || wanting [first,second]) = false := by
    delta odd unnamed wanting
    simp only [Std.HashSet.contains_ofList]
    rw [← one_is,← two_is]
    cbv
  obtain ⟨o,w⟩ := Bool.or_eq_false_iff.mp names
  have f1 : framed first = false := by delta framed; reads_object
  have f2 : framed second = false := by delta framed; reads_object
  rw [← go_is]
  unfold System.suits
  simp only [a1,a2,a3,a4,g,r1,r2,Bool.and_false,Bool.false_and,go_bind,r0,ok_bind,ps,Bool.false_eq_true,ite_false,Option.isNone_none,Option.any_none,Bool.true_and,
    Bool.false_or,List.forIn_cons,List.forIn_nil,objects_first,objects_second,m1,m2,List.any_cons,List.any_nil,Bool.or_false,u1,u2,go_pure,List.nil_append,
    List.cons_append,o,f1,f2,w]

end LinkShared.Run
