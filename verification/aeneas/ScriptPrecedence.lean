import ArgsState

/-! Whether an option or a linker script chooses the entry and the raw output format. -/
open Aeneas Aeneas.Std Result ControlFlow
namespace bald_args_state
open precedence
open bald_args_common (EntryPoint)
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ]

/-- An option always wins. LLD otherwise takes a script's name. GNU ld takes it too, unless its built-in script is
still read afterwards, and a script that replaces the layout without a name leaves `start`. -/
theorem entry_exact (e : EntryPoint) (script : Option (alloc.vec.Vec Std.U8)) (layout : Layout) (replaced lld : Bool) :
    precedence.entry e script layout replaced lld = ok (
      if e matches .CommandLine _ then e
      else match script with
        | some text => if !lld && !replaced && layout matches .Augmented true then e else .Script text
        | none => if !lld && layout matches .Replaced then .ScriptFallback else e) := by
  cases e <;> cases script <;> rcases layout with _ | (_ | _) | _ <;> cases replaced <;> cases lld <;>
    simp [precedence.entry,EntryPoint.explicit]

private theorem keeps {T : Type} (lld : Bool) (slot : Option T) (x : T) :
    ∃ k r, bald_script_clause_policy.Repeated.keep .OutputFormat lld = ok k ∧
      bald_script_clause_policy.Keep.offer k slot x = ok (r,slot.or (some x)) := by
  cases lld <;> cases slot <;>
    simp [bald_script_clause_policy.Repeated.keep,bald_script_clause_policy.Keep.offer,core.option.Option.replace,
      core.option.Option.is_some]

/-- Any number of `OUTPUT_FORMAT`s: the first counts. -/
theorem first_format {T : Type} (directives : Slice T) (lld : Bool) :
    precedence.script_format directives lld = ok directives.val.head? := by
  suffices all : ∀ n i (slot : Option T), directives.val.length - i ≤ n →
      precedence.script_format_loop ⟨directives,i⟩ lld slot = ok (slot.or (directives.val.drop i).head?) by
    have := all _ 0 none (Nat.le_refl _)
    simpa [precedence.script_format,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
      core.slice.Slice.iter] using this
  intro n
  induction n with
  | zero =>
    intro i slot enough
    unfold precedence.script_format_loop
    rw [loop.eq_def]
    have past : ¬ i < directives.val.length := by omega
    simp [precedence.script_format_loop.body,core.slice.iter.IteratorSliceIter.next,past,List.drop_eq_nil_of_le (Nat.le_of_not_lt past)]
  | succ n ih =>
    intro i slot enough
    unfold precedence.script_format_loop
    rw [loop.eq_def]
    by_cases inside : i < directives.val.length
    · obtain ⟨k,r,keep,offer⟩ := keeps lld slot directives.val[i]
      have rest := ih (i + 1) (slot.or (some directives.val[i])) (by omega)
      unfold precedence.script_format_loop at rest
      have step : precedence.script_format_loop.body lld ⟨directives,i⟩ slot =
          ok (cont (⟨directives,i + 1⟩,slot.or (some directives.val[i]))) := by
        have next : core.slice.iter.IteratorSliceIter.next (⟨directives,i⟩ : core.slice.iter.Iter T) =
            ok (some directives.val[i],⟨directives,i + 1⟩) := by
          simp [core.slice.iter.IteratorSliceIter.next,inside]
          rfl
        simp only [precedence.script_format_loop.body,next,keep,offer,bind_ok,bind_tc_ok,uncurry]
      simp only [step,bind_ok,bind_tc_ok]
      rw [rest,List.drop_eq_getElem_cons inside]
      cases slot <;> simp
    · simp [precedence.script_format_loop.body,core.slice.iter.IteratorSliceIter.next,inside,List.drop_eq_nil_of_le (Nat.le_of_not_lt inside)]

/-- `--oformat` replaces a script's raw format, except that LLD ignores its ELF spelling. -/
theorem raw_exact {T : Type} (option : Option (Option T)) (script : Option T) (lld : Bool) :
    precedence.raw_format option script lld = ok (match option with
      | none => script
      | some format => if lld then format.or script else format) := by
  rcases option with _ | _ | _ <;> cases lld <;> simp [precedence.raw_format]

#print axioms entry_exact
#print axioms first_format
#print axioms raw_exact
end bald_args_state
