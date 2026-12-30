import ArgsDiagnostics
import LiteralText
import Straight

/-! Which color setting the early errors of a link follow. -/
open Aeneas Aeneas.Std Result ControlFlow
namespace bald_args_diagnostics
set_option linter.unusedSimpArgs false
attribute [local implicit_reducible] Str

/-- The rest of a text after a literal. -/
def after (literal text : Str) : Option Str := if literal.val <+: text.val then some (Str.dropBytes text literal.val.length) else none

private theorem stripped (text literal : Str) : core.str.Str.strip_prefix core.str.pattern.PatternStr text literal = ok (after literal text) := by
  by_cases h : Slice.val literal <+: Slice.val text
  · have t : (Slice.val literal).isPrefixOf (Slice.val text) = true := List.isPrefixOf_iff_prefix.mpr h
    simp [core.str.Str.strip_prefix,core.str.pattern.width,t,after,h]
  · have t : (Slice.val literal).isPrefixOf (Slice.val text) = false := by
      rw [Bool.eq_false_iff]; exact fun c => h (List.isPrefixOf_iff_prefix.mp c)
    simp [core.str.Str.strip_prefix,core.str.pattern.width,t,after,h]

/-- The words for a mode. -/
def word (value : Str) : Option ColorMode :=
  if value = toStr "always" then some .Always else if value = toStr "never" then some .Never
  else if value = toStr "auto" then some .Auto else none

theorem color_word (value : Str) : ColorMode.parse value = ok (word value) := by
  simp only [ColorMode.parse,core.str.traits.PartialEqStr.eq,bind_ok,bind_tc_ok,decide_eq_true_eq,word]
  split_ifs <;> rfl

/-- What an option asks for. A value that is no mode is left to the terminal, as `auto` is. -/
def asks (arg : Str) : Option ColorMode :=
  if arg = toStr "--color-diagnostics" ∨ arg = toStr "-color-diagnostics" then some .Always
  else if arg = toStr "--no-color-diagnostics" ∨ arg = toStr "-no-color-diagnostics" then some .Never
  else ((after (toStr "--color-diagnostics=") arg).or (after (toStr "-color-diagnostics=") arg)).map fun value => (word value).getD .Auto

private theorem asked (arg : Str) : requested arg = ok (asks arg) := by
  have always : word (toStr "always") = some .Always := by simp [word]
  have never : word (toStr "never") = some .Never := by
    have : toStr "never" ≠ toStr "always" := by decide +kernel
    simp [word,this]
  simp only [requested,color_value,core.str.traits.PartialEqStr.eq,bind_ok,bind_tc_ok,decide_eq_true_eq,asks,stripped]
  by_cases h1 : arg = toStr "--color-diagnostics"
  · simp only [eq_true h1,true_or,ite_true,bind_ok,bind_tc_ok,color_word,always,lift,core.option.Try.branch]; rfl
  by_cases h2 : arg = toStr "-color-diagnostics"
  · simp only [h1,eq_true h2,or_true,ite_true,ite_false,bind_ok,bind_tc_ok,color_word,always,lift,core.option.Try.branch]; rfl
  by_cases h3 : arg = toStr "--no-color-diagnostics"
  · simp only [h1,h2,eq_true h3,or_self,true_or,ite_true,ite_false,bind_ok,bind_tc_ok,color_word,never,lift,core.option.Try.branch]; rfl
  by_cases h4 : arg = toStr "-no-color-diagnostics"
  · simp only [h1,h2,h3,eq_true h4,or_self,or_true,ite_true,ite_false,bind_ok,bind_tc_ok,color_word,never,lift,core.option.Try.branch]; rfl
  simp only [h1,h2,h3,h4,or_self,ite_false,bind_ok,bind_tc_ok]
  cases after (toStr "--color-diagnostics=") arg with
  | some v => cases h : word v <;> simp [core.option.Option.or_else,core.option.Try.branch,core.option.FromResidual.from_residual,color_word,lift,core.option.Option.unwrap_or,h]
  | none =>
    cases e : after (toStr "-color-diagnostics=") arg with
    | none => simp [core.option.Option.or_else,core.option.Try.branch,core.option.FromResidual.from_residual,color_value.closure.Insts.CoreOpsFunctionFnOnceTupleOptionShared1Str,
        color_value.closure.Insts.CoreOpsFunctionFnOnceTupleOptionShared1Str.call_once,stripped,e]
    | some v => cases h : word v <;> simp [core.option.Option.or_else,core.option.Try.branch,core.option.FromResidual.from_residual,color_value.closure.Insts.CoreOpsFunctionFnOnceTupleOptionShared1Str,
        color_value.closure.Insts.CoreOpsFunctionFnOnceTupleOptionShared1Str.call_once,stripped,e,color_word,lift,core.option.Option.unwrap_or,h]

/-- The arguments read as options: not the operand of an earlier one, and none from `--` on. -/
def options (separate : Str → Bool) : Bool → List Str → List Str
  | _, [] => []
  | true, _ :: args => options separate false args
  | false, arg :: args => if arg = toStr "--" then [] else arg :: options separate (separate arg) args

private theorem quiet (separate : Str → Bool) (args : List Str) : ∀ operand, (∀ a ∈ args, asks a = none) →
    (options separate operand args).filterMap asks = [] := by
  induction args with
  | nil => intro operand _; cases operand <;> rfl
  | cons a args ih =>
    intro operand none_
    have rest := fun b mem => none_ b (List.mem_cons_of_mem _ mem)
    cases operand with
    | true => exact ih false rest
    | false =>
      by_cases stop : a = toStr "--"
      · simp [options,stop]
      · simp [options,stop,none_ a (by simp),ih _ rest]

private theorem scan {F : Type} (fn : core.ops.function.Fn F Str Bool) (f : F) (separate : Str → Bool)
    (call : ∀ a, fn.call f a = ok (separate a)) (args : Slice Str) (last : Std.Usize) (inside : last.val < args.val.length)
    (silent : ∀ a ∈ args.val.drop (last.val + 1), asks a = none)
    (i : Std.Usize) (mode : ColorMode) (operand : Bool) (at_ : i.val ≤ last.val) :
    color_mode_with_operands_loop fn ⟨⟨⟨args,i.val⟩⟩,i⟩ f last mode operand (toStr "--") =
      ok ((((options separate operand (args.val.drop i.val)).filterMap asks).getLast?).getD mode) := by
  have here : i.val < args.val.length := by omega
  obtain ⟨j,sum,sum',is⟩ := Straight.plusSize i 1#usize (by have := args.property; change i.val + 1 ≤ _; omega)
  have is : j.val = i.val + 1 := is
  have next : core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorCopied
      (core.iter.traits.iterator.IteratorSliceIter Str) (Shared0T.Insts.CoreMarkerCopy Str)) ⟨⟨⟨args,i.val⟩⟩,i⟩ =
        ok (some (i,args.val[i.val]),⟨⟨⟨args,j.val⟩⟩,j⟩) := by
    simp [core.iter.adapters.enumerate.IteratorEnumerate.next,core.iter.adapters.copied.IteratorCopied.next,
      core.slice.iter.IteratorSliceIter.next,here,sum,is]
    rfl
  have rest (more : i ≠ last) := fun mode operand =>
    scan fn f separate call args last inside silent j mode operand
      (by have : i.val ≠ last.val := fun e => more (UScalar.eq_of_val_eq e); omega)
  unfold color_mode_with_operands_loop at rest ⊢
  rw [loop.eq_def,List.drop_eq_getElem_cons here,← is]
  generalize loop _ = go at rest ⊢
  simp only [color_mode_with_operands_loop.body,next,bind_ok,bind_tc_ok,uncurry,core.str.traits.PartialEqStr.eq,asked,call]
  generalize args.val[i.val] = arg
  have over (e : i = last) (operand : Bool) : (options separate operand (args.val.drop j.val)).filterMap asks = [] :=
    quiet separate _ operand (by rw [is,e]; exact silent)
  cases operand with
  | true =>
    by_cases e : i = last
    · simp [e,options,over e]
    · simp [e,options,rest e]
  | false =>
    by_cases stop : arg = toStr "--"
    · simp [stop,options]
    · by_cases e : i = last
      · cases h : asks arg <;> simp [e,options,over e,stop,h]
      · cases h : asks arg <;> simp [e,options,rest e,stop,h,List.getLast?_cons]
termination_by last.val - i.val
decreasing_by
  have : i.val ≠ last.val := fun e => more (UScalar.eq_of_val_eq e)
  omega

/-- The last setting among the options counts, and without one the terminal decides. An operand that looks like a
setting is none, and nothing after `--` is. -/
theorem color_choice {F : Type} (fn : core.ops.function.Fn F Str Bool) (f : F) (separate : Str → Bool)
    (call : ∀ a, fn.call f a = ok (separate a)) (args : Slice Str) :
    color_mode_with_operands fn args f = ok (((options separate false args.val).filterMap asks).getLast?.getD .Auto) := by
  obtain ⟨r,next,run,found,_⟩ := core.slice.iter.IteratorSliceIter.rposition.spec
    (color_mode_with_operands.closure.Insts.CoreOpsFunctionFnMutTupleShared2Shared3StrBool fn) ()
    (core.slice.iter.Iter.Insts.CoreIterTraitsExact_sizeExactSizeIteratorSharedT Str)
    (core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT Str)
    (fun a => (asks a).isSome) ⟨args,0⟩ (fun x _ => by
      simp [color_mode_with_operands.closure.Insts.CoreOpsFunctionFnMutTupleShared2Shared3StrBool,
        color_mode_with_operands.closure.Insts.CoreOpsFunctionFnMutTupleShared2Shared3StrBool.call_mut,asked])
  simp only [color_mode_with_operands,core.slice.Slice.iter,bind_ok,bind_tc_ok,run]
  cases r with
  | none =>
    have none_ : ∀ a ∈ args.val, asks a = none := by simpa [core.slice.iter.LastMatch] using found
    simp [quiet separate args.val false none_]
  | some last =>
    obtain ⟨before,x,after_,shape,is,_,silent⟩ := found
    have shape : args.val = before ++ x :: after_ := by simpa using shape
    have go := scan fn f separate call args last (by simp [shape,is])
      (by rw [shape,is]; simpa [List.drop_append] using silent) 0#usize .Auto false (by simp)
    simpa [core.iter.traits.iterator.Iterator.copied.default,core.iter.traits.iterator.Iterator.enumerate.trait_default,
      core.iter.traits.iterator.Iterator.enumerate.default] using go

/-- Only `auto` asks the terminal. -/
theorem color_shown {F : Type} (fn : core.ops.function.FnOnce F Unit Bool) (mode : ColorMode) (detect : F) :
    mode.resolved fn detect = match mode with
      | .Always => ok true
      | .Never => ok false
      | .Auto => fn.call_once detect () := by
  cases mode <;> rfl

/-- `-o` takes the next word. -/
def output : core.ops.function.Fn Unit Str Bool where
  FnMutInst := {
    FnOnceInst := { call_once := fun _ a => ok (decide (a = toStr "-o")) }
    call_mut := fun f a => ok (decide (a = toStr "-o"),f) }
  call := fun _ a => ok (decide (a = toStr "-o"))

/-- `--color-diagnostics -o --no-color-diagnostics -- --no-color-diagnostics` -/
theorem color_example : color_mode_with_operands output (.from [toStr "--color-diagnostics",toStr "-o",toStr "--no-color-diagnostics",
    toStr "--",toStr "--no-color-diagnostics"] (by simp; scalar_tac)) () = ok .Always := by
  rw [color_choice output () (fun a => decide (a = toStr "-o")) fun _ => rfl]
  have no : after (toStr "--color-diagnostics=") (toStr "-o") = none ∧ after (toStr "-color-diagnostics=") (toStr "-o") = none := by decide +kernel
  simp [options,LiteralText.toStr_inj,asks,no]

#print axioms color_word
#print axioms color_choice
#print axioms color_shown
#print axioms color_example
end bald_args_diagnostics
