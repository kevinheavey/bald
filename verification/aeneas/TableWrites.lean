import DrainChoice

/-! What the drain writes into the table when it loads a member. Each of the
member's definitions raises the byte of its name. After them the byte again
records the strongest loaded definition. The write itself goes through an
atomic, which the translation does not show, so `Writes` takes the bytes
that `promotion` returns to be the ones stored. -/
open Aeneas Aeneas.Std Result bald_resolve_extract_pipeline
open LinkResolve (Object Defn)
namespace TableWrites
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open SeedNeeds (State state level strongest strongest_le)
abbrev Symbol := bald_input_facts.member.LazySym

/-- The definition that a member's symbol stands for, as the archive index
classifies it. -/
def Shows : Symbol → Option Defn → Prop
  | .StrongUndef _, x => x = none
  | .WeakUndef _, x => x = none
  | .Def _, x => ∃ d, x = some d ∧ level d = 1
  | .Common _, x => ∃ d, x = some d ∧ level d = 2
  | .StrongDef _, x => ∃ d, x = some d ∧ level d = 3

/-- Bald and the reference order definitions alike. -/
theorem defines_exact {s : Symbol} {x : Option Defn} (h : Shows s x) :
    bald_resolve_extract_queue.defines s = ok (x.map fun d => state (level d)) := by
  cases s <;> simp only [Shows] at h
  case StrongUndef | WeakUndef => subst h; rfl
  all_goals
    obtain ⟨d,rfl,l⟩ := h
    simp only [Option.map_some,l]
    rfl

/-- A definition replaces the byte exactly if it is stronger. -/
theorem promotion_exact (n : Nat) (small : n ≤ 3) (b : Std.U8) :
    ∃ r, bald_resolve_lazy_table.Definition.promotion (state n) b = ok r ∧ (r.getD b).val = max b.val n := by
  have byte : ∃ i : Std.U8, i.val = n ∧
      bald_resolve_lazy_table.Definition.promotion (state n) b = core.bool.Bool.then_some (decide (i > b)) i := by
    refine ⟨UScalar.cast .U8 (Aeneas.Std.Discriminant.read_discriminant (state n)),?_,by
      unfold bald_resolve_lazy_table.Definition.promotion; simp [lift]⟩
    have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases this with h | h | h | h <;> subst h <;>
      simp [state,Discriminant.read_discriminant,bald_resolve_lazy_table.Definition.read_discriminant]
  obtain ⟨i,value,run⟩ := byte
  rw [run]
  by_cases more : i > b
  · refine ⟨some i,by simp [core.bool.Bool.then_some,more],?_⟩
    have : b.val < i.val := more
    simp only [Option.getD_some]
    omega
  · refine ⟨none,by simp [core.bool.Bool.then_some,more],?_⟩
    have : ¬b.val < i.val := more
    simp only [Option.getD_none]
    omega

/-- The byte of one name while the drain goes through the symbols with that name. -/
inductive Writes : List Symbol → Std.U8 → Std.U8 → Prop
  | done {b} : Writes [] b b
  | skip {s rest b last} : bald_resolve_extract_queue.defines s = ok none → Writes rest b last → Writes (s :: rest) b last
  | raise {s rest b d r last} : bald_resolve_extract_queue.defines s = ok (some d) →
      bald_resolve_lazy_table.Definition.promotion d b = ok r → Writes rest (r.getD b) last → Writes (s :: rest) b last

theorem level_le (x : Defn) : level x ≤ 3 := by unfold level; split_ifs <;> omega

theorem writes_max {ss : List Symbol} {b last : Std.U8} (w : Writes ss b last) {xs : List (Option Defn)}
    (shows_ : List.Forall₂ Shows ss xs) : last.val = max b.val (((xs.filterMap id).map level).foldr max 0) := by
  induction w generalizing xs with
  | done => cases shows_; simp
  | skip none_ _ ih =>
    cases shows_ with
    | @cons _ x _ _ one rest =>
      have := defines_exact one
      rw [none_] at this
      cases x with
      | none => simpa using ih rest
      | some d => simp at this
  | raise some_ run _ ih =>
    cases shows_ with
    | @cons _ x _ _ one rest =>
      have := defines_exact one
      rw [some_] at this
      cases x with
      | none => simp at this
      | some y =>
        simp only [Option.map_some,ok.injEq,Option.some.injEq] at this
        subst this
        obtain ⟨r',run',value⟩ := promotion_exact (level y) (level_le y) _
        rw [run] at run'
        simp only [ok.injEq] at run'
        subst run'
        rw [ih rest,value]
        simp only [List.filterMap_cons,id_eq,List.map_cons,List.foldr_cons]
        omega

theorem foldr_append (l r : List Nat) : (l ++ r).foldr max 0 = max (l.foldr max 0) (r.foldr max 0) := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.cons_append,List.foldr_cons,ih]; omega

/-- After a member is loaded, each byte again records the strongest loaded
definition of its name. -/
theorem loaded_exact {live : List Object} {o : Object} {k : Nat} {ss : List Symbol} {b last : Std.U8}
    (w : Writes ss b last) (before : b.val = strongest live k) {xs : List (Option Defn)} (shows_ : List.Forall₂ Shows ss xs)
    (all : xs.filterMap id = o.defs.filter (·.key == k)) : last.val = strongest (live ++ [o]) k := by
  rw [writes_max w shows_,all,before]
  simp only [strongest,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.filter_append,
    List.map_append,foldr_append]

#print axioms defines_exact
#print axioms promotion_exact
#print axioms loaded_exact
end TableWrites
