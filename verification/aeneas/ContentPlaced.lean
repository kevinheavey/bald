import ContentRanges

/-! The copy jobs of a link without a plan. Each is made on its own, from the place of its input
section. If the layout keeps the places apart, so are the jobs. -/
open Aeneas Aeneas.Std Result bald_output_content_validate bald_output_apply_types
open bald_layout_merge_types (OutputSection)
namespace ContentPlaced

variable {σ : Type} [Foreign σ] [ForeignCalls σ]

theorem bound {A B : Type} {x : Result A} {f : A → Result B} {y : B} (h : (x >>= f) = ok y) : ∃ a, x = ok a ∧ f a = ok y := by
  cases x with
  | ret a => exact ⟨a, rfl, by simpa using h⟩
  | vis e k => simp at h
  | div => simp at h

omit [Foreign σ] [ForeignCalls σ] in
theorem summed {a b c : Std.U64} (h : U64.checked_add a b = some c) : c.val = a.val + b.val := by
  have := U64.checked_add_bv_spec a b
  rw [h] at this
  exact this.2.1

/-- A step with `?` in a function that succeeds. -/
theorem kept {A B : Type} {r : core.result.Result A anyhow.Error}
    {g : core.ops.control_flow.ControlFlow (core.result.Result Never anyhow.Error) A → Result (core.result.Result B anyhow.Error)} {y : B}
    (h : (core.result.Result.Insts.CoreOpsTry.branch r >>= g) = ok (.Ok y))
    (back : ∀ e, g (.Break e) = core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual B (core.convert.FromSame anyhow.Error) e) :
    ∃ a, r = .Ok a ∧ g (.Continue a) = ok (.Ok y) := by
  cases r with
  | Ok a => exact ⟨a, rfl, by simpa [core.result.Result.Insts.CoreOpsTry.branch] using h⟩
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch, back, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h

/-- `internal_context` keeps a value. -/
theorem known {A C : Type} {inst : core.fmt.Display C} {o : Option A} {c : C} {a : A}
    (h : core.option.Option.Insts.Bald_errorInternalErrorExt.internal_context inst o c = ok (.Ok a)) : o = some a := by
  unfold core.option.Option.Insts.Bald_errorInternalErrorExt.internal_context at h
  cases o with
  | some b => simpa using h
  | none => simp at h

/-- The range of the output that a link writes. -/
theorem range_exact {out : ValidatedOutput} {start : bald_address_domains.FileOffset} {len : Std.U64} {r : OutputRange}
    (h : ValidatedOutput.range out start len = ok (.Ok r)) : r.start.val = start.val ∧ r.len.val = len.val ∧ start.val + len.val ≤ out.len.val := by
  have small : ∀ {x : Std.U64} {y : Std.Usize}, core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from x = ok (.Ok y) → y.val = x.val := by
    intro x y run
    rcases ContentRanges.narrow x with ⟨z, run', v⟩ | run' <;>
      (unfold Usize.Insts.CoreConvertTryFromFileOffsetTryFromIntError.try_from at run'
       rw [run] at run'
       simp only [ok.injEq, core.result.Result.Ok.injEq, reduceCtorEq] at run')
    rw [run', v]
  have mapped : ∀ {F : Type} {inst : core.ops.function.FnOnce F core.num.error.TryFromIntError anyhow.Error} {f : F}
      {r : core.result.Result Std.Usize core.num.error.TryFromIntError} {y : Std.Usize},
      core.result.Result.map_err inst r f = ok (.Ok y) → r = .Ok y := by
    intro F inst f r y run
    cases r with
    | Ok a => simpa [core.result.Result.map_err] using run
    | Err e => unfold core.result.Result.map_err at run; obtain ⟨_, _, run⟩ := bound run; simp at run
  unfold ValidatedOutput.range at h
  obtain ⟨a, isA, h1⟩ := bound h
  obtain ⟨b, isB, h2⟩ := bound h1
  obtain ⟨first, rfl, h3⟩ := kept h2 fun _ => rfl
  dsimp only at h3
  obtain rfl := mapped isB
  obtain ⟨a', isA', h4⟩ := bound h3
  obtain ⟨b', isB', h5⟩ := bound h4
  obtain ⟨count, rfl, h6⟩ := kept h5 fun _ => rfl
  dsimp only at h6
  obtain rfl := mapped isB'
  have vf := small isA
  have vc := small isA'
  obtain ⟨o, isO, h7⟩ := bound h6
  obtain rfl := known h7
  unfold OutputRange.within at isO
  simp only [lift, bind_ok] at isO
  have sum := Usize.checked_add_bv_spec first count
  cases e : Usize.checked_add first count with
  | none => simp [e] at isO
  | some z =>
    simp only [e] at isO sum
    split at isO
    · rename_i le
      simp only [ok.injEq, Option.some.injEq] at isO
      subst isO
      have := sum.2.1
      exact ⟨vf, vc, by scalar_tac⟩
    · simp at isO

omit [ForeignCalls σ] in
/-- The job covers the bytes of the input section's place, and the address is that of the first. -/
theorem placed {section_ : bald_input_types.InputSectionId} {offset size : Std.U64} {o : OutputSection} {out : ValidatedOutput} {j : Job}
    (h : placed_job section_ offset size o out = ok (.Ok j)) :
    j.section = section_ ∧ j.output.start.val = o.offset.val + offset.val ∧ j.output.len.val = size.val ∧
      offset.val + size.val ≤ o.size.val ∧ ContentRanges.stop j ≤ out.len.val ∧ j.addr.val = o.addr.val + offset.val := by
  unfold placed_job at h
  simp only [lift, bind_ok] at h
  obtain ⟨r1, isEnd, h1⟩ := bound h
  obtain ⟨last, rfl, h2⟩ := kept h1 fun _ => rfl
  dsimp only at h2
  have last_ := summed (known isEnd)
  split at h2
  · obtain ⟨_, _, no⟩ := bound h2; simp at no
  rename_i fits
  obtain ⟨s, isS, h3⟩ := bound h2
  obtain ⟨r2, isStart, h4⟩ := bound h3
  obtain ⟨start, rfl, h5⟩ := kept h4 fun _ => rfl
  dsimp only at h5
  obtain rfl := known isStart
  obtain ⟨r3, isRange, h6⟩ := bound h5
  obtain ⟨range, rfl, h7⟩ := kept h6 fun _ => rfl
  dsimp only at h7
  obtain ⟨a, b, c⟩ := range_exact isRange
  obtain ⟨r4, isAddr, h8⟩ := bound h7
  obtain ⟨addr, rfl, h9⟩ := kept h8 fun _ => rfl
  dsimp only at h9
  have addr_ := summed (known isAddr)
  have start_ : start.val = o.offset.val + offset.val := by
    unfold bald_address_domains.FileOffset.checked_add at isS
    simp only [lift, bind_ok] at isS
    cases sum : U64.checked_add o.offset offset with
    | none => simp [sum] at isS
    | some z => simp [sum] at isS; subst isS; exact summed sum
  simp only [ok.injEq, core.result.Result.Ok.injEq] at h9
  subst h9
  refine ⟨rfl, by simp only [a, start_], b, by scalar_tac, by simp only [ContentRanges.stop, a, b]; exact c, addr_⟩

/-- Two places do not share a byte of the file. -/
def Apart (o : OutputSection) (offset size : Nat) (o' : OutputSection) (offset' size' : Nat) : Prop :=
  o.offset.val + offset + size ≤ o'.offset.val + offset' ∨ o'.offset.val + offset' + size' ≤ o.offset.val + offset

omit [ForeignCalls σ] in
/-- No byte has two jobs if the layout keeps the places apart. -/
theorem placed_apart {s s' : bald_input_types.InputSectionId} {offset size offset' size' : Std.U64} {o o' : OutputSection}
    {out : ValidatedOutput} {j j' : Job} (h : placed_job s offset size o out = ok (.Ok j)) (h' : placed_job s' offset' size' o' out = ok (.Ok j'))
    (apart : Apart o offset.val size.val o' offset'.val size'.val) :
    ContentRanges.stop j ≤ j'.output.start.val ∨ ContentRanges.stop j' ≤ j.output.start.val := by
  obtain ⟨_, a, b, _⟩ := placed h
  obtain ⟨_, a', b', _⟩ := placed h'
  unfold ContentRanges.stop
  rw [a, b, a', b']
  exact apart

#print axioms placed
#print axioms placed_apart

end ContentPlaced
