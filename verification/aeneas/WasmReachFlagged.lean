import WasmReachBegin
import WasmReachRecords

/-! What `begin_exact` gives in the words of the claim: the exports that flags and options ask for (`Walked.Roots.flagged`), and the files whose
constructors run. -/
open Aeneas Aeneas.Std Result bald_wasm_gc_walk
open WasmLink.Meaning (Selected Link)
namespace WasmReach
variable {σ : Type} [Foreign σ] [Calls σ]
variable {N T K D : Type} {inst : roots.Names N} {names : N} {policy : roots.Policy} {objects : Slice Object} {res : Ref → Ref} {orig : Ref → Option Ref}
  {find : Str → Option Ref}

/-- **Bald's symbols are those of the files.** The reader of objects owes this for a definition that no COMDAT group drops. -/
structure Mirrors (objs : List Object) (active : List Bool) (l : Link) (object : Nat → Nat) : Prop where
  defined : ∀ r s, l.symbol? r = some s → l.defines r = true → s.kind ≠ .section_ → active[object r.1]? = some true ∧ ∃ o t,
    objs[object r.1]? = some o ∧ o.symbols.val[r.2]? = some t ∧ t.kind.val ≠ 3 ∧ ¬Undefined t ∧ ¬Dropped o t ∧ t.flags.val = s.flags

/-- **What selection says about the names of chosen definitions.** The linker has no name of its own there, no other signature came first, and no
wrapper took the name. Under `--wrap`, a definition can have another symbol that keeps its body. Any other stands for itself. -/
structure Owns (inst : roots.Names N) (names : N) (objs : List Object) (res : Ref → Ref) (orig : Ref → Option Ref) (l : Link) (object : Nat → Nat) : Prop where
  original : ∀ q p, orig q = some p → res p = p ∧ p.1 = q.1 ∧ ∀ (o : Object) (t t' : Symbol), objs[q.1.val]? = some o → o.symbols.val[q.2.val]? = some t →
    o.symbols.val[p.2.val]? = some t' → standing o t' = standing o t ∧ t'.flags = t.flags
  named : ∀ q p, orig q = some p → ∀ o, objs[q.1.val]? = some o → p.2.val < o.symbols.val.length
  either : ∀ q r s, row q = (object r.1, r.2) → l.symbol? r = some s → l.chosen[s.name]? = some r → (orig q).isSome = true ∨ res q = q
  free : ∀ q r s t, row q = (object r.1, r.2) → l.symbol? r = some s → l.chosen[s.name]? = some r →
    inst.internal names q t ≠ ok true ∧ inst.suppressed names t ≠ ok true ∧ inst.unwrapped names t (lead res orig q) ≠ ok true

omit [Calls σ] in
/-- **Each definition that its flags or an option export is marked.** The premise `all` is the last part of `begin_exact`. -/
theorem flagged_exact {m : Marks} {l : Link} {object : Nat → Nat} {made} {active : Slice Bool} (mirrors : Mirrors objects.val active.val l object)
    (owns : Owns inst names objects.val res orig l object) (every : policy.export_all = l.options.exportAll) (shared : policy.export_dynamic = l.options.exportDynamic)
    (all : ∀ (r : Ref) o s, active.val[r.1.val]? = some true → objects.val[r.1.val]? = some o → o.symbols.val[r.2.val]? = some s → s.kind.val ≠ 3 →
        ¬Undefined s → ¬Dropped o s → s.flags.val &&& 3 ≠ 2 → inst.internal names r s ≠ ok true → inst.suppressed names s ≠ ok true →
        inst.unwrapped names s (lead res orig r) ≠ ok true → Asked objects.val res orig policy r s →
        (∀ o t, objects.val[(lead res orig r).1.val]? = some o → o.symbols.val[(lead res orig r).2.val]? = some t → ¬Undefined t) →
        held m.symbols (res (lead res orig r)))
    (r : WasmLink.Meaning.Row) (s : WasmLink.Symbol) (sym : l.symbol? r = some s) (defines : l.defines r = true) (kind : s.kind ≠ .section_)
    (global : WasmLink.Meaning.Symbol.isLocal s = false) (chosen : l.chosen[s.name]? = some r)
    (asked : WasmLink.Meaning.Symbol.exported s = true ∨ l.options.exportAll = true ∨ l.options.exportDynamic = true ∧ WasmLink.Meaning.Symbol.hidden s = false) :
    (marksOf m).reaches (selected objects.val res object made) (object r.1, r.2) := by
  obtain ⟨on, o, t, ho, ht, k, own, there, flags⟩ := mirrors.defined r s sym defines kind
  have one := (List.getElem?_eq_some_iff.mp ho).1
  have two := (List.getElem?_eq_some_iff.mp ht).1
  obtain ⟨q, eq⟩ : ∃ q : Ref, row q = (object r.1, r.2) :=
    ⟨(⟨BitVec.ofNat _ (object r.1)⟩, ⟨BitVec.ofNat _ r.2⟩), Prod.ext (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_of_lt_succ (Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le one objects.property))) (by scalar_tac)))
      (Nat.mod_eq_of_lt (by have := o.symbols.property; scalar_tac))⟩
  obtain ⟨e1, e2⟩ := Prod.mk.inj eq
  rw [← e1] at on ho
  rw [← e2] at ht
  have either := owns.either q r s eq sym chosen
  obtain ⟨internal, first, wraps⟩ := owns.free q r s t eq sym chosen
  -- The symbol that the definition goes by.
  have by_ : (lead res orig q).1 = q.1 ∧ res (lead res orig q) = lead res orig q ∧ ∃ t', o.symbols.val[(lead res orig q).2.val]? = some t' ∧
      standing o t' = standing o t ∧ t'.flags = t.flags := by
    unfold lead
    cases e : orig q with
    | none =>
      rw [e] at either
      have e := either.resolve_left (by simp)
      simp only [Option.getD_none]
      exact ⟨by rw [e], by rw [e, e], t, by rw [e]; exact ht, rfl, rfl⟩
    | some p =>
      obtain ⟨self, same, stands⟩ := owns.original q p e
      have ht' := List.getElem?_eq_getElem (owns.named q p e o ho)
      exact ⟨same, self, _, ht', stands o t _ ho ht ht'⟩
  obtain ⟨same, self, t', ht', stands, like⟩ := by_
  have marked := all q o t on ho ht k own there (by simpa [WasmLink.Meaning.Symbol.isLocal, flags] using global) internal first wraps ?_ ?_
  · rw [self] at marked
    refine ⟨row (lead res orig q), ⟨_, rfl, marked⟩, by simp [row, same, e1], ?_⟩
    simp only [selected, row, same, ← e1, ← e2, ho, Option.bind_some, ht, ht', stands]
  · rcases asked with a | a | ⟨a, b⟩
    · exact .inr (.inl ⟨by simpa [WasmLink.Meaning.Symbol.exported, flags] using a, either⟩)
    · exact .inl (every.trans a)
    · refine .inr (.inr ⟨shared.trans a, fun o1 t1 ho1 ht1 => ?_⟩)
      rw [same] at ho1
      cases Option.some.inj (ho1.symm.trans ho)
      cases Option.some.inj (ht1.symm.trans ht')
      rw [like, flags]
      simpa [WasmLink.Meaning.Symbol.hidden] using b
  · intro o1 t1 ho1 ht1
    rw [same] at ho1
    cases Option.some.inj (ho1.symm.trans ho)
    cases Option.some.inj (ht1.symm.trans ht')
    unfold Undefined
    rw [like]; exact own

omit [Calls σ] in
/-- **Each definition that an option names is marked** (`Walked.Roots.asked`). `names_exact` in `WasmNames` gives its place in the queue `q0`, and `begin_exact`
that all of the queue is marked. Selection owes that the queued symbol leads to what was chosen for the name. -/
theorem asked_exact {m : Marks} {l : Link} {object : Nat → Nat} {made}
    {objs : List Object} {q0 : List Ref} (queued : ∀ r ∈ q0, held m.symbols (res r))
    (leads : ∀ text r, text ∈ l.options.entry.toList ++ l.options.exports ++ l.options.exportsIfDefined → l.chosen[text]? = some r →
      ∃ q ∈ q0, (row (res q)).1 = object r.1 ∧ (selected objs res object made).symbol (row (res q)) = (selected objs res object made).symbol (object r.1, r.2)) :
    ∀ text r, text ∈ l.options.entry.toList ++ l.options.exports ++ l.options.exportsIfDefined → l.chosen[text]? = some r →
      (marksOf m).reaches (selected objs res object made) (object r.1, r.2) := by
  intro text r asks chosen
  obtain ⟨q, mem, file, same⟩ := leads text r asks chosen
  exact ⟨_, ⟨_, rfl, queued q mem⟩, file, same⟩

/-- **A file with anything marked has its roots, and its constructors run.** The premise `files` is a part of `begin_exact`. -/
theorem runs_exact {m : Marks} {l : Link} {object : Nat → Nat} {made} {active : Slice Bool} {gc : Bool} {promoted : List Bool} {live : List Nat}
    {t : WasmLink.Meaning.Thing} {f : Nat} (has : ((marksOf m).marks (selected objects.val res object made) l live).has t) (file : t.file? = some f)
    (there : active.val[object f]? = some true)
    (files : ∀ (i : Std.Usize) o, active.val[i.val]? = some true → objects.val[i.val]? = some o → Standing objects.val res find gc promoted m i o)
    (every : active.val.length = objects.val.length) :
    ∃ (i : Std.Usize) (o : Object), i.val = object f ∧ objects.val[i.val]? = some o ∧ Rooted o i find (fun r => held m.symbols (res r)) m.data ∧ Runs gc promoted i o := by
  have found : ∃ i : Std.Usize, i.val = object f ∧ (Present m i ∨ Touched objects.val m i) := by
    have at_ : ∀ {q : Ref} {n : Nat}, row q = (object f, n) → q.1.val = object f := fun e => (Prod.mk.inj e).1
    cases t <;> simp only [WasmLink.Meaning.Thing.file?, Option.some.injEq, reduceCtorEq] at file <;> subst file
    · obtain ⟨_, _, _, _, q, e, h⟩ := has
      exact ⟨q.1, at_ e, .inl ⟨q, rfl, .inl h⟩⟩
    · obtain ⟨_, _, _, _, q, e, h⟩ := has
      exact ⟨q.1, at_ e, .inl ⟨q, rfl, .inr (.inr (.inl h))⟩⟩
    · obtain ⟨_, _, _, _, _, ⟨q, rfl, h⟩, e, stands⟩ := has
      refine ⟨q.1, e, .inr ?_⟩
      obtain ⟨o, ho, stands⟩ := Option.bind_eq_some_iff.mp stands
      obtain ⟨s, hs, stands⟩ := Option.bind_eq_some_iff.mp stands
      refine ⟨q, o, s, rfl, h, ho, hs, fun u => ?_⟩
      unfold standing at stands
      rw [ite_eq_left (show s.flags.val &&& 0x10 ≠ 0 from u)] at stands
      cases stands
    · obtain ⟨_, _, _, _, q, e, h⟩ := has
      exact ⟨q.1, at_ e, .inl ⟨q, rfl, .inr (.inr (.inr h))⟩⟩
    · obtain ⟨q, e, h⟩ := has
      exact ⟨q.1, at_ e, .inl ⟨q, rfl, .inr (.inl h)⟩⟩
  obtain ⟨i, e, h⟩ := found
  have inside := (List.getElem?_eq_some_iff.mp there).1
  have ho := List.getElem?_eq_getElem (l := objects.val) (i := i.val) (by omega)
  rcases files i _ (by rw [e]; exact there) ho with ⟨rooted, runs, _⟩ | ⟨_, _, quiet, none_⟩
  · exact ⟨i, _, e, ho, rooted, runs⟩
  · exact (h.elim none_ quiet).elim

#print axioms flagged_exact
#print axioms asked_exact
#print axioms runs_exact
end WasmReach
