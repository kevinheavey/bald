import WasmReachFlags
import WasmReachMembers

/-! From the options to the marks: the symbols that are asked for, what files keep, and the walk from there. Between these steps, `walk`
queues more symbols for the names of exports. -/
open Aeneas Aeneas.Std Result bald_wasm_gc_walk
namespace WasmReach
variable {σ : Type} [Foreign σ] [Calls σ]

/-- Nothing is marked yet. -/
structure Fresh (m : Marks) : Prop where
  sound : Sound m
  symbols : ∀ r, ¬held m.symbols r
  code : ∀ r, ¬held m.code r
  data : ∀ r, ¬held m.data r
  globals : ∀ r, ¬Marked.has m.globals r
  tags : ∀ r, ¬Marked.has m.tags r

/-- Whether `walk` runs the constructors of a file: it never waited, was promoted, or has none. -/
def Runs (gc : Bool) (promoted : List Bool) (i : Std.Usize) (o : Object) : Prop :=
  ¬(gc = true ∧ o.lazy = true) ∨ promoted[i.val]? = some true ∨ o.constructors.val = []

/-- **What `walk` keeps of a file:** all its roots and what they lead to. An archive member can stay out under `--gc-sections`, if no
definition in it is live. Then nothing of it is marked. -/
def Standing (objs : List Object) (res : Ref → Ref) (find : Str → Option Ref) (gc : Bool) (promoted : List Bool) (m : Marks) (i : Std.Usize) (o : Object) : Prop :=
  Rooted o i find (fun r => held m.symbols (res r)) m.data ∧ Runs gc promoted i o ∧ (gc = false → Whole o i m) ∨
    gc = true ∧ o.lazy = true ∧ ¬Touched objs m i ∧ ¬Present m i

variable {N T K D : Type} {inst : roots.Names N} {names : N} {policy : roots.Policy} {objects : Slice Object} {res : Ref → Ref} {orig : Ref → Option Ref}
  {find : Str → Option Ref} {rinst : core.ops.function.Fn T Ref Ref} {resolve : T} {look look' : core.ops.function.Fn K Str (Option Ref)} {kept kept' : K}
  {tells : core.ops.function.Fn D Str Bool} {describes : D}

/-- **The marks of the ordered walk, from the options on.** They are closed. Every definition that is asked for is marked, and every file
has its roots. -/
theorem begin_exact (numbered : ∀ o ∈ objects.val, Numbered o) (answers : Answers inst names res orig)
    (resolves : ∀ r r', rinst.call resolve r = ok r' → r' = res r) (finds : ∀ n r, look.call kept n = ok r → r = find n)
    (finds' : ∀ n r, look'.call kept' n = ok r → r = find n)
    {q0 q1 q2 q3 q4 q5 : Queue} {m0 m1 m2 : Marks} {a b : reach.Members} {active : Slice Bool} {out : alloc.vec.Vec (Ref × Ref)}
    {pending : alloc.vec.Vec Std.Usize} (fresh : Fresh m0)
    (asks : roots.symbols inst q0 names policy objects active = ok (out, q1)) (more : ∀ r ∈ q1.val, r ∈ q2.val)
    (keeps : roots.files look tells q2 m0 policy.gc objects active kept describes = ok (.Ok pending, q3, m1)) (more' : ∀ r ∈ q3.val, r ∈ q4.val)
    (before : reach.members m1 objects pending.slice = ok a)
    (run : reach.reach rinst look' q4 m1 a objects resolve kept' = ok (.Ok (), q5, m2, b)) :
    Inv objects.val res [] m2 ∧ (∀ r ∈ q0.val, held m2.symbols (res r)) ∧
      (∀ (i : Std.Usize) o, active.val[i.val]? = some true → objects.val[i.val]? = some o → Standing objects.val res find policy.gc b.promoted.val m2 i o) ∧
      ∀ (r : Ref) o s, active.val[r.1.val]? = some true → objects.val[r.1.val]? = some o → o.symbols.val[r.2.val]? = some s → s.kind.val ≠ 3 →
        ¬Undefined s → ¬Dropped o s → s.flags.val &&& 3 ≠ 2 → inst.internal names r s ≠ ok true → inst.suppressed names s ≠ ok true →
        inst.unwrapped names s (lead res orig r) ≠ ok true → Asked objects.val res orig policy r s →
        (∀ o t, objects.val[(lead res orig r).1.val]? = some o → o.symbols.val[(lead res orig r).2.val]? = some t → ¬Undefined t) →
        (r, lead res orig r) ∈ out.val ∧ held m2.symbols (res (lead res orig r)) := by
  obtain ⟨grow, listed⟩ := symbols_exact asks
  have start : Inv objects.val res q2.val m0 := ⟨fresh.sound, fun r _ _ h => (fresh.symbols r h).elim, fun r _ _ h => (fresh.code r h).elim,
    fun r _ _ h => (fresh.data r h).elim⟩
  obtain ⟨grown, files⟩ := files_exact numbered finds start keeps
  have wider : Inv objects.val res q4.val m1 := ⟨grown.inv.sound, grown.inv.defined,
    fun r o c h ho hc n mem => (grown.inv.code r o c h ho hc n mem).imp (more' _) id, fun r o c h ho hc n mem => (grown.inv.data r o c h ho hc n mem).imp (more' _) id⟩
  obtain ⟨inv, le, queued, promoted, members, home⟩ := walk_exact numbered resolves finds' wider before run
  have marked : ∀ r ∈ q1.val, held m2.symbols (res r) := fun r mem => queued r (more' r (grown.queue r (more r mem)))
  -- Marks come from a live definition, or from the start.
  have home : Home objects.val (First objects.val active.val policy.gc) m2 := home _ fun i h => .inl <| (grown.adds i h).resolve_left fun ⟨r, _, h⟩ => by
    rcases h with h | h | h | h
    · exact fresh.code r h
    · exact fresh.data r h
    · exact fresh.globals r h
    · exact fresh.tags r h
  refine ⟨inv, fun r mem => marked r (grow r mem), fun i o on ho => ?_, fun r o s on ho hs kind own there shared internal first wraps asked defines => ?_⟩
  · have := files i o (List.getElem?_eq_some_iff.mp on).1 on ho
    by_cases lazy : policy.gc = true ∧ o.lazy = true
    · rw [ite_eq_left lazy] at this
      rcases this with waits | none_
      · rcases members i waits with done | out
        · exact .inl ⟨(promoted i o done ho).mono (fun r h => h.resolve_left (by simp)) fun _ h => h, .inr (.inl done), fun e => by rw [lazy.1] at e; cases e⟩
        · exact .inr ⟨lazy.1, lazy.2, out, fun h => (home i h).elim (fun f => f.2 o ho lazy) out⟩
      · exact .inl ⟨none_.2 _ _, .inr (.inr none_.1), fun e => by rw [lazy.1] at e; cases e⟩
    · rw [ite_eq_right lazy] at this
      exact .inl ⟨this.1.mono (fun r mem => queued r (more' r mem)) le.data, .inl lazy, fun e => (this.2 e).mono le⟩
  · obtain ⟨o', s', x, ho', hs', ran, all⟩ := listed r o on ho (List.getElem?_eq_some_iff.mp hs).1
    cases Option.some.inj (ho'.symm.trans ho)
    cases Option.some.inj (hs'.symm.trans hs)
    obtain ⟨mem, out⟩ := all _ _ (root_exact answers numbered ho hs kind own there shared internal first wraps asked defines ran)
    exact ⟨out rfl, marked _ mem⟩

#print axioms begin_exact
end WasmReach
