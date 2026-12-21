import LinkReferenceScript

/-! The placement and audit use the same strict interpreter. If the
first pass cannot resolve an expression, the only additional facts it
can use are derived from its own final labels and output descriptions. -/
namespace LinkReference.Packing.ScriptLayout
open LinkObjects Relr.Dynamic

def checkedEnv (ctx : Globals) (e : Script.Env) (ps : List Part) (cs : List Script.Command)
    (p : Plan ps) :=
  if (walk ctx e ps cs).isSome then e
  else {e with later := some (Forward.facts (Forward.shadowed cs) p)}

theorem strict_execution {ctx : Globals} {e : Script.Env} {ps : List Part}
    {cs : List Script.Command} {p : Plan ps} (ok : execute ctx e ps cs = some p) :
    walk ctx (checkedEnv ctx e ps cs p) ps cs = some p := by
  unfold execute Forward.resolve at ok
  split at ok
  · rename_i q direct
    cases ok
    simp [checkedEnv,direct]
  · rename_i miss
    have empty : walk ctx e ps cs = none := by
      cases hit : walk ctx e ps cs with
      | none => rfl
      | some q => exact (miss q hit).elim
    obtain ⟨later,_,ok⟩ := Script.bind_ok.mp ok
    obtain ⟨out,done,ok⟩ := Script.bind_ok.mp ok
    obtain ⟨_,same,ok⟩ := Script.bind_ok.mp ok
    cases ok
    have fixed := of_decide_eq_true (Script.guard_ok same)
    simpa only [checkedEnv,empty,Option.isSome_none,Bool.false_eq_true,ite_false,fixed] using done

/-- Filtering the final bindings cannot change the winning value.
The test uses the name alone, so all occurrences pass or all fail. -/
private theorem visible {xs : Bindings} {s : String} {v : Nat × Option String}
    (keep : String → Bool) (hit : (xs.filter (fun x => keep x.1)).lookup s = some v) :
    xs.lookup s = some v := by
  have pass : keep s := by
    obtain ⟨_,_,eq,_⟩ := List.lookup_eq_some_iff.mp hit
    have mem : (s,v) ∈ xs.filter (fun x => keep x.1) := by simp [eq]
    exact (List.mem_filter.mp mem).2
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨k,val⟩ := x
    by_cases eq : s = k
    · subst k
      simpa [pass] using hit
    · have diff : (s == k) = false := by simpa using eq
      rw [List.lookup_cons,diff]
      cases h : keep k <;> apply ih <;> simpa [h,List.lookup_cons,diff] using hit

theorem late_values {ps : List Part} (cs : List Script.Command) (p : Plan ps) :
    let f := Forward.facts (Forward.shadowed cs) p
    f.sections = p.sections ∧ ∀ s v, f.symbols.lookup s = some v → p.symbols.lookup s = some v := by
  exact ⟨rfl,fun _ _ h => visible (fun s => !s.startsWith "\x01" && !(Forward.shadowed cs).contains s) h⟩

theorem field_extent (e : Script.Env) (l : Script.Later) (k : String) (x : Script.Section)
    (current : e.body = some k) (known : l.sections.lookup k = some x) :
    Script.read {e with later := some l}.forData "SIZEOF" k = some (Script.plain e x.size) := by
  simp [Script.read,Script.Env.forData,current,known,Script.plain]

theorem defined_in_order (e : Script.Env) (l : Script.Later) (k : String) :
    Script.read {e with later := some l} "DEFINED" k = Script.read e "DEFINED" k := by
  rfl

theorem strict_top (j : Job) (cs : List Script.Command) (e : Script.Env) (n : String) (t : Script.Tree) :
    (globals j cs).top e n t = Script.top e n t := rfl

theorem strict_body (j : Job) (cs : List Script.Command) (e : Script.Env) (n : String) (t : Script.Tree) :
    (globals j cs).put e n t = ScriptWords.assign e n t ∧
    (globals j cs).test e t = (do let x ← Script.eval e t; guard (x.n != 0)) := by
  refine ⟨?_,rfl⟩
  cases hit : ScriptWords.assign e n t <;> simp [Globals.put,globals,hit]

end LinkReference.Packing.ScriptLayout
