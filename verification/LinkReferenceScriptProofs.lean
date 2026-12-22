import LinkReferencePackedProofs
import LinkReferenceSpacingProofs
import LinkReferenceScriptForwardProofs
import DynScriptClaims

/-! Relate selectors on live parts to the standalone script interpreter.
The projection forgets bytes and fixups but preserves the very same
occurrences, order, sort keys, and first-match behavior. -/
namespace LinkReference.Packing.ScriptLayout
open LinkObjects Relr.Dynamic

theorem selected {ps : Pool} {acts : List Script.Action}
    {s : Selection ps.parts} (ok : select ps acts = some s) :
    (inputs s.events).map input = Script.distribution acts (ps.parts.map input) ∧
    s.left.parts.map input = Script.leftover acts (ps.parts.map input) := by
  induction acts generalizing ps with
  | nil => cases ok; exact ⟨rfl,rfl⟩
  | cons a acts ih =>
    have noMatches : (ps.parts.map input).filter (fun _ => false) = [] := by simp
    have allLeft : (ps.parts.map input).filter (fun _ => true) = ps.parts.map input := List.filter_eq_self.mpr (by simp)
    cases a with
    | bytes => contradiction
    | assign n t =>
      rw [select] at ok
      obtain ⟨tail,pass,ok⟩ := Script.bind_ok.mp ok
      cases ok
      simpa [inputs,List.filterMap_cons,Event.part,Script.distribution,Script.leftover,
        Script.skipInputs,Script.takeInputs,Script.sortedInputs,Script.accepts,Script.acceptsName,noMatches,allLeft] using ih pass
    | check t | fill t =>
      rw [select] at ok
      obtain ⟨tail,pass,ok⟩ := Script.bind_ok.mp ok
      cases ok
      simpa [inputs,List.filterMap_cons,Event.part,Script.distribution,Script.leftover,
        Script.skipInputs,Script.takeInputs,Script.sortedInputs,Script.accepts,Script.acceptsName,noMatches,allLeft] using ih pass
    | select sel =>
      rw [select] at ok
      obtain ⟨tail,pass,ok⟩ := Script.bind_ok.mp ok
      cases ok
      obtain ⟨dist,left⟩ := ih pass
      rw [Script.distribution,Script.leftover,Script.skipInputs,List.filter_map]
      conv at dist => rhs; rw [(ps.take_eq sel).2]
      conv at left => rhs; rw [(ps.take_eq sel).2]
      refine ⟨?_,left⟩
      simp only [inputs,List.filterMap_append,List.filterMap_map,Function.comp_def,Event.part,
        List.filterMap_some,List.map_append]
      unfold inputs at dist
      rw [(ps.take_eq sel).1,dist,Script.takeInputs,Script.sortedInputs,List.filter_map]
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

/-- Even without a contribution, execute every assignment and
assertion. A successful zero-size body reserves no hidden padding. -/
theorem empty_body {ctx : Globals} {e f : Script.Env} {c : Script.Command} {es : List Event}
    (absent : inputs es = []) (active : es ≠ []) (ok : empty ctx e c es = some f) :
    ∃ k a target, Script.exponent e c = some k ∧ Script.position e c (2^k) k = some a ∧
      Script.Load.start e c a (2^k) ctx.surveying = some target ∧
      f.dot = a ∧ f.sections = (c.name,⟨a,target.lma,0,2^k⟩)::e.sections ∧
      interpret ctx {e with
        dot := a,body := some c.name,sections := f.sections,
        symbols := (emptyName c.name,a,none)::e.symbols} es = some ([],a,f.symbols) := by
  have test : es.isEmpty = false := by simpa using active
  simp only [empty,test,Bool.and_false,Bool.false_eq_true,ite_false] at ok
  obtain ⟨k,minimum,ok⟩ := Script.bind_ok.mp ok
  obtain ⟨a,pos,ok⟩ := Script.bind_ok.mp ok
  obtain ⟨target,load,ok⟩ := Script.bind_ok.mp ok
  obtain ⟨_,fit,ok⟩ := Script.bind_ok.mp ok
  obtain ⟨ds,body,ok⟩ := Script.bind_ok.mp ok
  obtain ⟨_,zero,ok⟩ := Script.bind_ok.mp ok
  cases ok
  have bound := of_decide_eq_true ((Bool.and_eq_true ..).mp (Script.guard_ok fit)).2
  have result := scheduled (Nat.le_refl a)
    (Nat.lt_trans bound (by decide : 2^47 < Place.bound)) body
  rw [absent,eq_of_beq (Script.guard_ok zero)] at result
  exact ⟨k,a,target,minimum,pos,load,rfl,rfl,result⟩

/-- Replay the commands without any padding list as input. Each emitted
row uses the address from the preceding environment and the piece
addresses and final counter from direct body execution. -/
inductive Execution (ctx : Globals) : Script.Env → List Part → List Script.Command → List Group → Bindings → Prop where
  | done {e} : Execution ctx e [] [] [] e.symbols
  | assign {e f ps t cs gs syms} {c : Script.Command} (cmd : c.assignment = some t)
      (value : ctx.top e c.name t = some f) (rest : Execution ctx f ps cs gs syms) :
      Execution ctx e ps (c::cs) gs syms
  | skip {e f cs gs syms} {ps : Pool} {c : Script.Command} {s : Selection ps.parts} (out : c.assignment = none)
      (selected : select ps c.body = some s) (absent : inputs s.events = [])
      (executed : empty ctx e c s.events = some f)
      (rest : Execution ctx f s.left.parts cs gs syms) : Execution ctx e ps.parts (c::cs) gs syms
  | output {e cs gs current syms banks mem loads} {target : Script.Load.Target} {ps : Pool} {c : Script.Command} {s : Selection ps.parts} {g : Group} {a : Nat}
      (out : c.assignment = none) (selected : select ps c.body = some s)
      (parts : inputs s.events = g.parts) (name : g.name = c.name.toList.map Char.toNat)
      (storage : c.nobits → ∀ p ∈ g.parts, p.zeroFill)
      (minimum : Script.exponent e c = some g.exponent) (override : Subaligned c g.parts)
      (addr : Script.position e (attributes c g) g.align g.exponent = some a) (request : g.requested = some a)
      (source : Script.Load.start e (attributes c g) a g.align ctx.surveying = some target)
      (physical : g.load = target.request)
      (body : interpret ctx {e with
          dot := a, body := some c.name
          sections := (c.name,⟨a,target.lma,0,g.align⟩)::e.sections} s.events =
        some (place a g.parts g.padding,finish a g.parts g.padding,current))
      (fill : paintBody ctx g.zero {e with
          dot := a, body := some c.name
          sections := (c.name,⟨a,target.lma,0,g.align⟩)::e.sections} #[] s.events =
        some (g.fills.flatMap writes))
      (used : Script.spend e (attributes c g) a (finish a g.parts g.padding) = some mem)
      (charged : Script.Load.charge target (finish a g.parts g.padding-a) (g.zero && !e.lld) mem = some banks)
      (stored : Script.Load.store e.loads target (finish a g.parts g.padding-a) g.zero ctx.surveying = some loads)
      (rest : let stop := finish a g.parts g.padding
              Execution ctx {e with
                dot := stop, banks, loads, symbols := current
                sections := (c.name,⟨a,target.lma,stop-a,g.align⟩)::e.sections} s.left.parts cs gs syms) :
      Execution ctx e ps.parts (c::cs) (g::gs) syms

private theorem plannedFrom {ctx : Globals} {ps : Pool} {cmds : List Script.Command}
    {e : Script.Env} {out : Plan ps.parts} (ok : walkFrom ctx e ps cmds = some out) :
    (out.groups.flatMap Group.parts).map input =
      Script.distribution (Script.selectors cmds) (ps.parts.map input) ∧
    (∀ g ∈ out.groups, g.requested.isSome) ∧ Execution ctx e ps.parts cmds out.groups out.symbols := by
  induction cmds generalizing ps e with
  | nil =>
    rw [walkFrom] at ok
    split at ok <;> try contradiction
    cases ok
    rename_i exhausted
    refine ⟨rfl,by simp,?_⟩
    change Execution ctx e ps.parts [] [] e.symbols
    rw [exhausted]
    exact .done
  | cons c cs ih =>
    rw [walkFrom] at ok
    split at ok
    · rename_i h
      obtain ⟨_,value,ok⟩ := Script.bind_ok.mp ok
      obtain ⟨dist,fixed,steps⟩ := ih ok
      rw [Script.selectors,h]
      exact ⟨dist,fixed,.assign h value steps⟩
    · rename_i h
      obtain ⟨sel,run,ok⟩ := Script.bind_ok.mp ok
      obtain ⟨dist,skip⟩ := selected run
      have absent : c.assignment = none := by cases eq : c.assignment with
        | none => rfl
        | some t => exact (h _ eq).elim
      rw [Script.selectors,absent,entire_body,← dist,← skip]
      split at ok
      · rename_i empty
        obtain ⟨_,skip,ok⟩ := Script.bind_ok.mp ok
        obtain ⟨rest,pass,ok⟩ := Script.bind_ok.mp ok
        cases ok
        obtain ⟨seq,fixed,steps⟩ := ih pass
        exact ⟨by simpa only [empty,List.map_nil,List.nil_append] using seq,
          fixed,.skip absent run empty skip steps⟩
      · rename_i p tail picked
        split at ok <;> try contradiction
        obtain ⟨_,_,ok⟩ := Script.bind_ok.mp ok
        split at ok <;> try contradiction
        obtain ⟨_,minimum,ok⟩ := Script.bind_ok.mp ok
        obtain ⟨_,storage,ok⟩ := Script.bind_ok.mp ok
        obtain ⟨_,adjusted,ok⟩ := Script.bind_ok.mp ok
        obtain ⟨addr,position,ok⟩ := Script.bind_ok.mp ok
        obtain ⟨_,valid,ok⟩ := Script.bind_ok.mp ok
        obtain ⟨target,load,ok⟩ := Script.bind_ok.mp ok
        obtain ⟨ds,moves,ok⟩ := Script.bind_ok.mp ok
        obtain ⟨_,_,ok⟩ := Script.bind_ok.mp ok
        obtain ⟨mem,used,ok⟩ := Script.bind_ok.mp ok
        obtain ⟨banks,charged,ok⟩ := Script.bind_ok.mp ok
        obtain ⟨loads,stored,ok⟩ := Script.bind_ok.mp ok
        obtain ⟨rest,pass,ok⟩ := Script.bind_ok.mp ok
        cases ok
        obtain ⟨seq,fixed,steps⟩ := ih pass
        refine ⟨by simp only [List.flatMap_cons,List.map_append,seq,picked]; rfl,
          List.forall_mem_cons.mpr ⟨rfl,fixed⟩,.output absent run picked rfl ?_ minimum
            (of_decide_eq_true (Script.guard_ok adjusted)) position rfl load rfl ?_ (scheduled_fills moves) used charged stored steps⟩
        · intro required q m
          rw [← (Group.attributes m).2.1]
          simpa [required,Group.zero] using Script.guard_ok storage
        have bound := of_decide_eq_true ((Bool.and_eq_true _ _).mp (Script.guard_ok valid)).2
        have body := scheduled (Nat.le_refl addr)
          (Nat.lt_trans bound (by decide : 2^47 < Relr.Dynamic.Place.bound)) moves
        rw [picked] at body
        exact body

theorem planned {ctx : Globals} {ps : List Part} {cmds : List Script.Command}
    {e : Script.Env} {out : Plan ps} (ok : walk ctx e ps cmds = some out) :
    (out.groups.flatMap Group.parts).map input =
      Script.distribution (Script.selectors cmds) ((orderedInputs ps cmds).map input) ∧
    (∀ g ∈ out.groups, g.requested.isSome) ∧
    Execution ctx e (orderedInputs ps cmds) cmds out.groups out.symbols := by
  simp only [walk,Script.bind_ok] at ok
  obtain ⟨p,read,eq⟩ := ok
  cases eq
  exact plannedFrom (ps := .fresh (orderedInputs ps cmds)) read

/-- For a successful scripted link every row has a requested address
and the projection onto the dynamic script model is exactly its ordered
selector distribution, including inserted orphans. -/
theorem scripted {r : Request} {j : Job} {src : String}
    (ok : prepare r = .ok j) (source : j.options.script = some src) :
    ∃ commands, Script.script src = some commands ∧
      (let cmds := placedCommands j commands
       let xs := (orderedInputs j.parts cmds).map input
       ((design j).groups.flatMap Group.parts).map input =
         Script.distribution (Script.selectors cmds) xs) ∧
      (∀ g ∈ (design j).groups, g.requested.isSome) ∧
      (let ctx := globals j commands
       let cmds := placedCommands j commands
       let start := initial ctx src (headerSize ((runs (design j).groups).length + j.extraHeaders))
       Execution ctx (checkedEnv ctx start j.parts cmds (design j)) (orderedInputs j.parts cmds) cmds
         (design j).groups (design j).symbols) := by
  obtain ⟨p,pass⟩ := Option.isSome_iff_exists.mp (supported ok).2.1.2.2.1
  have same : design j = p := by simp [design,pass]
  rw [same]
  rw [proposed,source] at pass
  simp only [plan,Script.bind_ok] at pass
  obtain ⟨_,_,cs,parsed,_,_,_,run,_,arrays,eq⟩ := pass
  cases eq
  have walked := solved run
  simp only [Nat.zero_add] at walked
  exact ⟨cs,parsed,planned (strict_execution walked)⟩

/-- Sharing the archive and COMDAT selection preserves the exact root
list in input order, including repeated matches in different objects. -/
theorem keep_roots {opt : LinkOptions} {src cs} (source : opt.script = some src)
    (read : Script.script src = some cs) (s : LinkPlan.Source) (ps : List Part) :
    opt.scriptRoots s ps =
      (ps.filter fun p => LinkPlan.belongs s p.block && Script.kept (opt.fileRules s.input cs) p.scriptInput).map
        (fun p => p.block.id) ++
      LinkPlan.ScriptKeep.targets s
        ((ps.filter fun p => Script.kept (opt.fileRules s.input cs) p.scriptInput).map Part.block) := by
  rw [LinkOptions.scriptRoots,source,Option.bind_some,read]
  simp only [Script.Index.roots_eq,LinkPlan.selectBy_eq,List.filter_filter,Function.comp_def]

/-- A selected input matched by KEEP is a GC root and actually survives
in the plan, even when it has no incoming address-bearing references. -/
theorem keep_root {reg arc gc opt j ps p src cs}
    (parsed : parseWith reg arc gc opt .reference = .ok j)
    (decoded : decodeWith reg arc opt .reference = .ok (j.source.input,ps,j.absolute))
    (m : p ∈ ps) (chosen : LinkPlan.belongs j.source p.block)
    (source : opt.script = some src) (read : Script.script src = some cs)
    (keep : Script.kept (opt.fileRules j.source.input cs) p.scriptInput) :
    p.block.id ∈ j.source.roots ∧ p ∈ j.parts := by
  obtain ⟨roots,active⟩ := (parsed_plan parsed).roots decoded
  have root : p.block.id ∈ j.source.roots := by
    rw [roots,keep_roots source read]
    apply List.mem_append_right
    apply List.mem_append_right
    apply List.mem_append_left
    exact List.mem_map_of_mem (List.mem_filter.mpr ⟨m,by simp [chosen,keep]⟩)
  refine ⟨root,?_⟩
  rw [active]
  refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨m,chosen⟩,?_⟩
  simp only [Function.comp_apply,LinkPlan.reachable,Bool.or_eq_true,List.contains_iff_mem,
    LinkResolve.live_exact]
  exact .inr (.root root)

/-- Scanning a losing group makes a selected target live. No member of
the discarded group can reappear in the surviving part list. -/
theorem keep_discarded {reg arc gc opt j ps src cs} {p q : Part}
    (parsed : parseWith reg arc gc opt .reference = .ok j)
    (decoded : decodeWith reg arc opt .reference = .ok (j.source.input,ps,j.absolute))
    (source : opt.script = some src) (read : Script.script src = some cs)
    (m : p ∈ ps) (keep : Script.kept (opt.fileRules j.source.input cs) p.scriptInput)
    (lost : p.block.id ∈ LinkResolve.discarded j.source.input)
    (obj : p.block.object ∈ LinkResolve.select j.source.input)
    {g} (group : g ∈ p.block.object.groups) (inside : p.block.id ∈ g.sections)
    {b} (sibling : b ∈ j.source.blocks) (part : b.id ∈ g.sections)
    {k d} (edge : k ∈ LinkPlan.ScriptKeep.outgoing b)
    (win : LinkResolve.lookup j.source.input k = some d)
    (toPart : d.sectionId = q.block.id) (target : q ∈ ps)
    (live : q.block ∈ LinkPlan.selected j.source) :
    q.block.id ∈ j.source.roots ∧ q ∈ j.parts ∧ p ∉ j.parts := by
  obtain ⟨roots,active⟩ := (parsed_plan parsed).roots decoded
  have root : q.block.id ∈ j.source.roots := by
    rw [roots,keep_roots source read]
    apply List.mem_append_right
    apply List.mem_append_right
    apply List.mem_append_right
    refine LinkPlan.ScriptKeep.target.mpr
      ⟨⟨b,sibling,?_,k,edge,d,win,toPart⟩,List.mem_map_of_mem live⟩
    exact LinkPlan.ScriptKeep.member.mpr ⟨p.block,List.mem_map_of_mem (List.mem_filter.mpr
      ⟨m,keep⟩),lost,obj,g,group,inside,part⟩
  rw [active]
  refine ⟨root,List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨target,(List.mem_filter.mp live).2⟩,?_⟩,?_⟩
  · simp only [Function.comp_apply,LinkPlan.reachable,Bool.or_eq_true,List.contains_iff_mem,
      LinkResolve.live_exact]
    exact .inr (.root root)
  · intro present
    have chosen := (List.mem_filter.mp (List.mem_filter.mp present).1).2
    exact (of_decide_eq_true chosen).2.1 lost

end LinkReference.Packing.ScriptLayout
