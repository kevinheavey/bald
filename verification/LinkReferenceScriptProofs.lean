import LinkReferencePackedProofs
import DynScriptClaims

/-! Relate selectors on live parts to the standalone script interpreter.
The projection forgets bytes and fixups but preserves the very same
occurrences, order, sort keys, and first-match behavior. -/
namespace LinkReference.Packing.ScriptLayout
open LinkObjects Relr.Dynamic

theorem selected {ps : List Part} {acts : List Script.Action}
    {s : Selection ps} (ok : select ps acts = some s) :
    s.picked.map input = Script.distribution acts (ps.map input) ∧
    s.left.map input = Script.leftover acts (ps.map input) := by
  induction acts generalizing ps with
  | nil => cases ok; exact ⟨rfl,rfl⟩
  | cons a acts ih =>
    cases a <;> try contradiction
    rename_i sel
    rw [select] at ok
    obtain ⟨tail,pass,ok⟩ := Script.bind_ok.mp ok
    cases ok
    obtain ⟨dist,left⟩ := ih pass
    rw [Script.distribution,Script.leftover,Script.skipInputs,List.filter_map]
    refine ⟨?_,left⟩
    rw [List.map_append,dist,Script.takeInputs,Script.sortedInputs,List.filter_map]
    congr 1
    split
    · rfl
    · exact List.map_mergeSort fun _ _ _ _ => rfl

theorem entire_body (as bs : List Script.Action) (xs : List Merge.Input) :
    Script.distribution (as ++ bs) xs =
      Script.distribution as xs ++ Script.distribution bs (Script.leftover as xs) := by
  induction as generalizing xs with
  | nil => simp [Script.distribution,Script.leftover]
  | cons a as ih => simp [Script.distribution,Script.leftover,ih,List.append_assoc]

theorem planned {ps : List Part} {cmds : List Script.Command}
    {e : Script.Env} {out : Plan ps} (ok : walk e ps cmds = some out) :
    (out.groups.flatMap Group.parts).map input =
      Script.distribution (Script.selectors cmds) (ps.map input) ∧
    ∀ g ∈ out.groups, g.requested.isSome := by
  induction cmds generalizing ps e with
  | nil =>
    rw [walk] at ok
    split at ok <;> try contradiction
    cases ok
    simp [Script.selectors,Script.distribution]
  | cons c cs ih =>
    rw [walk] at ok
    split at ok
    · rename_i h
      obtain ⟨_,_,ok⟩ := Script.bind_ok.mp ok
      obtain ⟨_,_,ok⟩ := Script.bind_ok.mp ok
      simpa only [Script.selectors,h] using ih ok
    · rename_i h
      obtain ⟨⟨picked,left,perm⟩,run,ok⟩ := Script.bind_ok.mp ok
      obtain ⟨dist,skip⟩ := selected run
      have absent : c.assignment = none := by cases eq : c.assignment with
        | none => rfl
        | some t => exact (h _ eq).elim
      rw [Script.selectors,absent,entire_body,← dist,← skip]
      cases picked with
      | nil =>
        obtain ⟨rest,pass,ok⟩ := Script.bind_ok.mp ok
        cases ok
        exact ih pass
      | cons p tail =>
        dsimp only at ok
        split at ok <;> try contradiction
        obtain ⟨_,_,ok⟩ := Script.bind_ok.mp ok
        split at ok <;> try contradiction
        obtain ⟨_,_,ok⟩ := Script.bind_ok.mp ok
        obtain ⟨_,_,ok⟩ := Script.bind_ok.mp ok
        obtain ⟨rest,pass,ok⟩ := Script.bind_ok.mp ok
        cases ok
        obtain ⟨seq,fixed⟩ := ih pass
        simp only [List.flatMap_cons,List.map_append,seq,List.forall_mem_cons]
        exact ⟨rfl,rfl,fixed⟩

/-- For a successful scripted link every row has a requested address
and the projection onto the dynamic script model is exactly its ordered
selector distribution, including inserted orphans. -/
theorem scripted {r : Request} {j : Job} {src : String}
    (ok : prepare r = .ok j) (source : j.options.script = some src) :
    ∃ commands, Script.script src = some commands ∧
      (let xs := j.parts.map input
       ((design j).groups.flatMap Group.parts).map input =
         Script.distribution (Script.selectors (Script.expand false commands xs)) xs) ∧
      ∀ g ∈ (design j).groups, g.requested.isSome := by
  obtain ⟨p,pass⟩ := Option.isSome_iff_exists.mp (supported ok).2.1.2.2.1
  have same : design j = p := by simp [design,pass]
  rw [same]
  rw [proposed,source] at pass
  simp only [plan,Script.bind_ok] at pass
  obtain ⟨_,_,cs,parsed,_,_,run⟩ := pass
  exact ⟨cs,parsed,planned run⟩

/-- A selected input matched by KEEP is a GC root and actually survives
in the plan, even when it has no incoming address-bearing references. -/
theorem keep_root {reg arc gc opt j ps p src cs}
    (parsed : parseWith reg arc gc opt .reference = .ok j)
    (decoded : decodeWith reg arc opt .reference = .ok (j.source.input,ps,j.absolute))
    (m : p ∈ ps) (chosen : LinkPlan.belongs j.source p.block)
    (source : opt.script = some src) (read : Script.script src = some cs)
    (keep : Script.kept cs p.scriptInput) :
    p.block.id ∈ j.source.roots ∧ p ∈ j.parts := by
  obtain ⟨roots,active⟩ := (parsed_plan parsed).roots decoded
  have root : p.block.id ∈ j.source.roots := by
    rw [roots,LinkOptions.scriptRoots,source,Option.bind_some,read]
    apply List.mem_append_right
    apply List.mem_append_right
    exact List.mem_map_of_mem (List.mem_filter.mpr ⟨m,by simp [chosen,keep]⟩)
  refine ⟨root,?_⟩
  rw [active]
  refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨m,chosen⟩,?_⟩
  simp only [Function.comp_apply,LinkPlan.reachable,Bool.or_eq_true,List.contains_iff_mem,
    LinkResolve.live_exact]
  exact .inr (.root root)

end LinkReference.Packing.ScriptLayout
