import LinkReferenceAbiTables
import LinkReferenceArchScript
import LinkReferenceArchLoad
import LinkReferenceScriptSymbolProofs
import LinkReferenceScriptDataProofs
import LinkReferenceReadback

/-! Successful instruction layout binds exactly the script values
recomputed at the selected widths, including the recovered widths of
an independent image. Read canonical definitions from the written ELF. -/
namespace LinkReference.Arch.Script
open LinkObjects LinkResolve Relr.Elf ScriptSymbols
set_option maxRecDepth 4096

variable {t : Target} {opt : LinkOptions} {build : Build}
  {ds : List ScriptSymbols.Declaration} {result : InputPlan}

private theorem settled {initial previous seen fuel}
    (ok : t.settle opt build ds initial previous seen fuel = .ok result) :
    ∃ prior xs last, measure prior ds t.headers = .ok xs ∧
      build false (supply opt xs) = .ok result ∧ sameInputs initial result.job ∧
      t.observe result = .ok last ∧ Bound last xs ∧ stable prior last ds xs t.headers := by
  induction fuel generalizing previous seen with
  | zero => cases ok
  | succ fuel ih =>
    rw [Target.settle] at ok
    obtain ⟨xs,values,ok⟩ := bind_read ok
    obtain ⟨_,_,ok⟩ := bind_read ok
    obtain ⟨p,made,ok⟩ := bind_read ok
    obtain ⟨_,selected,ok⟩ := bind_read ok
    obtain ⟨last,placed,ok⟩ := bind_read ok
    obtain ⟨_,bound,ok⟩ := bind_read ok
    split at ok
    · rename_i accepted
      cases ok
      exact ⟨previous,xs,last,values,made,of_decide_eq_true (checked selected),placed,
        of_decide_eq_true (checked bound),of_decide_eq_true accepted⟩
    exact ih ok

/-- The stable replay in this conclusion is the premise of
ScriptSymbols.evaluated for every installed assignment. -/
theorem resolved (ok : t.resolve opt build = .ok result)
    (decl : declarations opt = .ok ds) (active : ds ≠ []) :
    ∃ trial prior xs last, build true (supply opt (ds.map placeholder)) = .ok trial ∧
      measure prior ds t.headers = .ok xs ∧ build false (supply opt xs) = .ok result ∧
      sameInputs trial.job result.job ∧ t.observe result = .ok last ∧ Bound last xs ∧
      stable prior last ds xs t.headers := by
  unfold Target.resolve at ok
  obtain ⟨decls,parsed,ok⟩ := bind_read ok
  rw [decl] at parsed
  cases parsed
  rw [ite_eq_right (by simpa using active)] at ok
  obtain ⟨trial,provisional,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨prior,xs,last,done⟩ := settled ok
  exact ⟨trial,prior,xs,last,provisional,done⟩

private theorem unique {x y : Assignment} (eq : view x = view y) : x = y := by
  rcases x with ⟨⟨_,_,_,_⟩,_,_⟩
  rcases y with ⟨⟨_,_,_,_⟩,_,_⟩
  simp only [view,Prod.mk.injEq] at eq
  obtain ⟨rfl,rfl,rfl⟩ := eq
  rfl

theorem published {arch j b xs a} (file : (image arch j).encode = some b)
    (bound : Bound j xs) (m : a ∈ xs) :
    lookup j.source.input (key a.name.bytes) = some a.defn ∧
    ∃ i, (outputTables j).firstGlobal ≤ i ∧
      Relr.Elf.Objects.readSymbol b 8 (outputTables j).st (outputTables j).strings i =
        .ok (assignedLabel j a).decoded := by
  obtain ⟨member,win⟩ := bound _ m
  obtain ⟨x,mx,e⟩ := List.mem_map.mp member
  cases unique e
  have label : assignedLabel j a ∈ labels j :=
    List.mem_append_right _ (List.mem_map_of_mem mx)
  have row := (output_labels j).mpr label
  obtain ⟨i,slot⟩ := List.mem_iff_getElem?.mp (List.mem_of_mem_tail row)
  have exec := Runtime.Image.correct file
  have cells : Present b ((outputTables j).abi j arch.machine).cells := (Present.append exec.1.2).2
  have space : (outputTables j).shoff ≤ b.size := by rw [exec.1.1]; exact Nat.le_add_right ..
  refine ⟨win,i,Nat.le_of_not_gt (fun h =>
    (by decide : (16:Nat) / 16 ≠ 0) ((global_boundary slot).mp h)),?_⟩
  have read := (OutputTables.abi_symbol _ j arch.machine cells space slot
    (.inl (List.mem_map_of_mem row)) a.name.clean).1
  have fixed : withEntry j (slots j) (assignedLabel j a) = assignedLabel j a := by
    simp [withEntry,assignedLabel,LinkReference.label]
  simpa only [fixed,ite_self] using read

/-- Connect script interpretation to the final producer and its
symbol rows. A change of width must not leave provisional bindings. -/
theorem linked {b} (ok : Target.resolve ⟨none,false⟩ opt build = .ok result)
    (decl : declarations opt = .ok ds) (active : ds ≠ [])
    (out : result.link = .ok b) :
    ∃ prior xs j, result.finish = .ok j ∧ stable prior j ds xs none ∧
      Loaded result.arch j (layout j) b ∧
      ∀ a ∈ xs, lookup j.source.input (key a.name.bytes) = some a.defn ∧
        ∃ i, (outputTables j).firstGlobal ≤ i ∧
          Relr.Elf.Objects.readSymbol b 8 (outputTables j).st (outputTables j).strings i =
            .ok (assignedLabel j a).decoded := by
  obtain ⟨_,prior,xs,j,_,_,_,_,observed,bound,fixed⟩ := resolved ok decl active
  obtain ⟨final,done,_,file,_,memory⟩ := Arch.linked out
  change result.finish = .ok j at observed
  rw [done] at observed
  cases observed
  exact ⟨prior,xs,j,done,fixed,memory,fun _ m => published file bound m⟩

private theorem observed_job {b stripped j rs l} (loc : Infer.locate result b stripped = .ok (j,rs,l)) :
    Target.observe ⟨some b,stripped⟩ result = .ok j := by
  obtain ⟨⟨shape,known⟩,found,ok⟩ := bind_read loc
  have eq : shape.job = j := by
    dsimp only at ok
    split at ok
    · split at ok <;> first | contradiction | cases ok; rfl
    · obtain ⟨_,_,done⟩ := bind_read ok
      cases done
      rfl
  simp [Target.observe,found,eq,Bind.bind,Except.bind,pure,Except.pure]

/-- Both audit modes use the same script inputs, including the
external program header size and observed instruction choices. -/
theorem audited {b stripped j l} (ok : Target.resolve ⟨some b,stripped⟩ opt build = .ok result)
    (decl : declarations opt = .ok ds) (active : ds ≠ [])
    (cert : Arch.audit result b stripped = .ok (j,l)) :
    ∃ prior xs observed rs, Infer.locate result b stripped = .ok (observed,rs,l) ∧
      stable prior observed ds xs (some (Packing.ScriptLayout.tableSize b)) ∧
      Bound observed xs ∧ j.source.input = observed.source.input ∧ Loaded result.arch j l b := by
  obtain ⟨_,prior,xs,plan,_,_,_,_,observed,bound,fixed⟩ := resolved ok decl active
  obtain ⟨pass,input,rs,loc,out⟩ := Audit.accepted cert
  rw [observed_job loc] at observed
  cases observed
  exact ⟨prior,xs,plan,rs,loc,fixed,bound,(materialized out).1,Arch.loaded pass⟩

theorem generated {base append src cs}
    (ok : t.words false base append = .ok result)
    (script : base.job.options.script = some src) (parsed : Relr.Dynamic.Script.script src = some cs)
    (data : Packing.ScriptWords.words cs ≠ []) :
    ∃ slots fs obj final,
      ScriptData.fields (base.job.parts.map Part.scriptInput)
        (Packing.ScriptOrphans.extend (base.job.options.fileRules base.job.source.input cs)
          (base.job.parts.map Part.scriptInput)).indexed = .ok slots ∧
      ScriptData.encode base.arch.machine base.arch.flags base.job.propertyRows fs = .ok obj ∧ append obj = .ok result ∧
      t.observe result = .ok final ∧ ScriptData.contents final t.headers slots = .ok fs ∧
      ∀ f ∈ fs, ScriptData.Represents final f := by
  obtain ⟨v,mat,done⟩ := bind_read ok
  obtain ⟨initial,slots,fs,obj,final,init,claimed,encoded,added,placed,_,actual,rep⟩ :=
    ScriptData.materialized mat script parsed (.inl data)
  cases init
  cases h : append obj with
  | error _ => simp [h,Functor.map,Except.map] at added
  | ok p =>
    simp [h,Functor.map,Except.map] at added
    cases added
    cases done
    exact ⟨slots,fs,obj,final,claimed,encoded,h,placed,actual,rep⟩

end LinkReference.Arch.Script
