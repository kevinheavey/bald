import InputSelection
import IteratorStream
import Straight

/-! After a failed native parse, only inputs outside binary scopes count, however the options and inputs mix.
Every option takes the words that belong to it and no more. -/
open Aeneas Aeneas.Std Result ControlFlow
open bald_input_selection wasm
namespace BinaryScope
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local implicit_reducible] Str

variable {T I : Type}

def Separate (arg : Std.Str) : Prop := arg ∈ [toStr "-b",toStr "--format",toStr "-format"]
def Short (arg : Std.Str) : Prop := arg ∈ [toStr "-bbinary",toStr "-belf",toStr "-bdefault"]
instance (arg) : Decidable (Separate arg) := inferInstanceAs (Decidable (_ ∈ _))
instance (arg) : Decidable (Short arg) := inferInstanceAs (Decidable (_ ∈ _))

/-- The text after a prefix. -/
def after (start arg : Std.Str) : Option Std.Str :=
  if start.val.isPrefixOf arg.val then some (Str.dropBytes arg start.val.length) else none

/-- The format that an option names, where a separate one is the next word. -/
def format (arg : Std.Str) (next : Option Std.Str) : Option Std.Str :=
  if Separate arg then next
  else if Short arg then some (Str.dropBytes arg 2)
  else (after (toStr "--format=") arg).or (after (toStr "-format=") arg)

/-- The inputs left when the open scope closes. -/
def closed (scope : BinaryProbeScope) (inputs : alloc.vec.Vec T) : List T :=
  match scope.start with
  | none => inputs.val
  | some n => inputs.val.take n.val

theorem finish_exact (scope : BinaryProbeScope) (inputs : alloc.vec.Vec T) :
    ∃ v : alloc.vec.Vec T, scope.finish inputs = ok (⟨none⟩,v) ∧ v.val = closed scope inputs := by
  obtain ⟨start⟩ := scope
  cases start with
  | none => exact ⟨inputs,rfl,rfl⟩
  | some n =>
    obtain ⟨v,cut,e⟩ := Straight.result (alloc.vec.Vec.truncate_spec inputs n)
    exact ⟨v,(Straight.pass cut _).trans rfl,e⟩

private theorem strip (start arg : Std.Str) :
    core.str.Str.strip_prefix core.str.pattern.PatternStr arg start = ok (after start arg) := by
  simp only [core.str.Str.strip_prefix,core.str.pattern.width,core.str.pattern.PatternStr,after,List.find?_cons,List.find?_nil]
  cases start.val.isPrefixOf arg.val <;> rfl

private theorem tail (arg : Std.Str) (short : Short arg) :
    core.str.traits.Str.index core.str.traits.SliceIndexRangeFromUsizeStr arg { start := 2#usize } = ok (Str.dropBytes arg 2) := by
  unfold Short at short
  simp only [List.mem_cons,List.not_mem_nil,or_false] at short
  rcases short with rfl | rfl | rfl <;>
  · simp only [core.str.traits.Str.index,Str.rangeIndex,core.str.Str.split_at]
    rw [ite_eq_left (by decide +kernel)]
    exact Straight.pass rfl _

/-- One option: the words taken, the scope closed and the scope opened. -/
theorem option_exact (it : core.iter.traits.iterator.Iterator I Std.Str) (scope : BinaryProbeScope) (arg : Std.Str)
    (rest rest' : I) (next : Option Std.Str) (step : it.next rest = ok (next,rest')) (inputs : alloc.vec.Vec T) :
    ∃ after : BinaryProbeScope × alloc.vec.Vec T,
      scope.rejected_option it arg rest inputs = ok (after.1,if Separate arg then rest' else rest,after.2) ∧
      match format arg next with
      | none => after = (scope,inputs)
      | some f => after.2.val = closed scope inputs ∧ after.1.start = if f = toStr "binary" then some after.2.len else none := by
  have run : ∀ (taken : I) (f : Option Std.Str), ∃ after : BinaryProbeScope × alloc.vec.Vec T,
      (match f with
        | none => ok (scope,taken,inputs)
        | some format1 => do
          let (_,inputs1) ← scope.finish inputs
          let o ← core.bool.Bool.then_some (decide (format1 = toStr "binary")) (alloc.vec.Vec.len inputs1)
          ok ({ start := o },taken,inputs1) : Result (BinaryProbeScope × I × alloc.vec.Vec T)) = ok (after.1,taken,after.2) ∧
      match f with
      | none => after = (scope,inputs)
      | some f => after.2.val = closed scope inputs ∧ after.1.start = if f = toStr "binary" then some after.2.len else none := by
    intro taken f
    cases f with
    | none => exact ⟨(scope,inputs),rfl,rfl⟩
    | some f =>
      obtain ⟨v,done,e⟩ := finish_exact scope inputs
      refine ⟨(⟨if f = toStr "binary" then some v.len else none⟩,v),?_,e,rfl⟩
      simp only [done,uncurry,bind_ok,bind_tc_ok,core.str.traits.PartialEqStr.eq,core.bool.Bool.then_some,decide_eq_true_eq]
  unfold BinaryProbeScope.rejected_option format
  by_cases a : arg = toStr "-b"
  · have s : Separate arg := by simp [Separate,a]
    simp only [core.str.traits.PartialEqStr.eq,a,decide_true,bind_ok,bind_tc_ok,ite_true,step,uncurry]
    rw [a] at s; simp only [s,ite_true]; exact run rest' next
  by_cases b : arg = toStr "--format"
  · have s : Separate arg := by simp [Separate,b]
    simp only [core.str.traits.PartialEqStr.eq,a,decide_false,Bool.false_eq_true,ite_false,bind_ok,bind_tc_ok]
    simp only [b,decide_true,bind_ok,bind_tc_ok,ite_true,step,uncurry]
    rw [b] at s; simp only [s,ite_true]; exact run rest' next
  by_cases c : arg = toStr "-format"
  · have s : Separate arg := by simp [Separate,c]
    simp only [core.str.traits.PartialEqStr.eq,a,b,decide_false,Bool.false_eq_true,ite_false,bind_ok,bind_tc_ok]
    simp only [c,decide_true,bind_ok,bind_tc_ok,ite_true,step,uncurry]
    rw [c] at s; simp only [s,ite_true]; exact run rest' next
  have s : ¬ Separate arg := by simp [Separate,a,b,c]
  simp only [core.str.traits.PartialEqStr.eq,a,b,c,s,decide_false,Bool.false_eq_true,ite_false,bind_ok,bind_tc_ok]
  by_cases h : Short arg
  · have t := tail arg h
    simp only [h,ite_true]
    by_cases d : arg = toStr "-bbinary"
    · simp only [t,d,decide_true,ite_true,bind_ok,bind_tc_ok,uncurry]
      rw [d] at t; simp only [t,uncurry,bind_ok,bind_tc_ok]; exact run rest (some (Str.dropBytes (toStr "-bbinary") 2))
    by_cases e : arg = toStr "-belf"
    · simp only [d,decide_false,Bool.false_eq_true,ite_false]
      simp only [e,decide_true,ite_true,bind_ok,bind_tc_ok,uncurry]
      rw [e] at t; simp only [t,uncurry,bind_ok,bind_tc_ok]; exact run rest (some (Str.dropBytes (toStr "-belf") 2))
    have g : arg = toStr "-bdefault" := by simpa [Short,d,e] using h
    simp only [d,e,decide_false,Bool.false_eq_true,ite_false,bind_ok,bind_tc_ok]
    simp only [g,decide_true,ite_true,bind_ok,bind_tc_ok,uncurry]
    rw [g] at t; simp only [t,uncurry,bind_ok,bind_tc_ok]; exact run rest (some (Str.dropBytes (toStr "-bdefault") 2))
  · have d : ¬ arg = toStr "-bbinary" := fun k => h (by simp [Short,k])
    have e : ¬ arg = toStr "-belf" := fun k => h (by simp [Short,k])
    have g : ¬ arg = toStr "-bdefault" := fun k => h (by simp [Short,k])
    simp only [d,e,g,h,decide_false,Bool.false_eq_true,ite_false,bind_ok,bind_tc_ok,strip,uncurry]
    have r := run rest ((after (toStr "--format=") arg).or (after (toStr "-format=") arg))
    cases x : after (toStr "--format=") arg with
    | none =>
      rw [x] at r
      simp only [core.option.Option.or_else,BinaryProbeScope.rejected_option.closure.Insts.CoreOpsFunctionFnOnceTupleOptionShared4Str.call_once,
        strip,bind_ok,bind_tc_ok,Option.none_or] at r ⊢
      exact r
    | some x' =>
      rw [x] at r
      simp only [core.option.Option.or_else,bind_ok,bind_tc_ok,Option.some_or] at r ⊢
      exact r

/-- What the parser meets: an option with the word after it, or an input. -/
inductive Event (T : Type)
  | word (arg : Std.Str) (next : Option Std.Str)
  | input (x : T)

/-- The calls that the parser makes for one event. -/
def feed (state : BinaryProbeScope × alloc.vec.Vec T) : Event T → Result (BinaryProbeScope × alloc.vec.Vec T)
  | .word arg next => do
      let (scope,_,inputs) ← state.1.rejected_option (core.iter.traits.iterator.IteratorOnce Std.Str) arg ⟨next⟩ state.2
      ok (scope,inputs)
  | .input x => do
      let inputs ← state.2.push x
      ok (state.1,inputs)

/-- The inputs that follow no option, or one that names another format. -/
def outside : Bool → List (Event T) → List T
  | _,[] => []
  | binary,.word arg next :: es => outside (match format arg next with | none => binary | some f => decide (f = toStr "binary")) es
  | binary,.input x :: es => (if binary then [] else [x]) ++ outside binary es

def count : List (Event T) → Nat
  | [] => 0
  | .word _ _ :: es => count es
  | .input _ :: es => count es + 1

/-- Any run of options and inputs, then the end of the scan. -/
theorem keeps_outside (es : List (Event T)) (scope : BinaryProbeScope) (inputs : alloc.vec.Vec T)
    (inside : ∀ n, scope.start = some n → n.val ≤ inputs.val.length) (room : inputs.val.length + count es ≤ Usize.max) :
    ∃ v : alloc.vec.Vec T, (do let state ← es.foldlM feed (scope,inputs); state.1.finish state.2) = ok (⟨none⟩,v) ∧
      v.val = closed scope inputs ++ outside scope.start.isSome es := by
  induction es generalizing scope inputs with
  | nil =>
    obtain ⟨v,done,e⟩ := finish_exact scope inputs
    exact ⟨v,(Straight.pass rfl _).trans done,by simp [outside,e]⟩
  | cons e es ih =>
    rw [List.foldlM_cons]
    cases e with
    | word arg next =>
      obtain ⟨⟨scope',inputs'⟩,run,spec⟩ := option_exact (core.iter.traits.iterator.IteratorOnce Std.Str) scope arg ⟨next⟩ ⟨none⟩ next rfl inputs
      have fed : feed (scope,inputs) (.word arg next) = ok (scope',inputs') := by
        simp only [feed,run,uncurry,bind_ok,bind_tc_ok]
      simp only [fed,bind_ok,bind_tc_ok]
      unfold outside
      cases f : format arg next with
      | none =>
        rw [f] at spec
        cases spec
        exact ih scope inputs inside (by simpa [count] using room)
      | some g =>
        rw [f] at spec
        obtain ⟨kept,start⟩ := spec
        dsimp only at kept start
        have shorter : inputs'.val.length ≤ inputs.val.length := by
          rw [kept]; unfold closed; split <;> simp
        obtain ⟨v,done,e⟩ := ih scope' inputs' (by
          intro n h; rw [start] at h; split at h <;> simp at h; rw [← h]; simp) (by simp only [count] at room; omega)
        refine ⟨v,done,?_⟩
        rw [e,← kept]
        unfold closed
        by_cases h : g = toStr "binary" <;> simp [start,h]
    | input x =>
      simp only [count] at room
      have fits : inputs.val.length < Usize.max := by omega
      obtain ⟨w,push,e⟩ := Straight.result (alloc.vec.Vec.push_spec inputs x fits)
      have fed : feed (scope,inputs) (.input x) = ok (scope,w) := by
        simp only [feed,push,bind_ok,bind_tc_ok]
      simp only [fed,bind_ok,bind_tc_ok]
      obtain ⟨v,done,k⟩ := ih scope w (by intro n h; have := inside n h; rw [e]; simp; omega) (by rw [e]; simp; omega)
      refine ⟨v,done,?_⟩
      rw [k]
      simp only [outside,closed]
      cases h : scope.start with
      | none => simp [e]
      | some n => simp [e,List.take_append_of_le_length (inside n h)]

/-- An attached operand takes no word. A separate one takes the next word, whatever it spells. -/
theorem operand_exact (it : core.iter.traits.iterator.Iterator I Std.Str) (spelling : Std.Str) (attached : Option Std.Str)
    (rest rest' : I) (next : Option Std.Str) (step : it.next rest = ok (next,rest')) (separate : Bool)
    (kind : bald_args_spelling.wasm.separate_value spelling = ok separate) :
    operand it spelling attached rest = ok (match attached,separate,next with
      | some value,_,_ => (.Ok value,rest)
      | none,false,_ => (.Err .JoinedOnly,rest)
      | none,true,some value => (.Ok value,rest')
      | none,true,none => (.Err .Missing,rest')) := by
  unfold operand
  cases attached with
  | some value => rfl
  | none =>
    simp only [kind,bind_ok,bind_tc_ok]
    cases separate with
    | false => rfl
    | true =>
      simp only [ite_true,step,uncurry,bind_ok,bind_tc_ok]
      cases next <;> exact Straight.pass rfl _

/-- The search order that an input keeps follows the last switch, and only the default one follows the output. -/
theorem static_exact (s : Search) (pic : Bool) :
    s.static_only pic = ok (match s with | .OutputDefault => !pic | .Static => true | .Dynamic => false) := by
  cases s <;> rfl

/-- The library markers say whether they matched, and change nothing else. -/
theorem markers_exact (m : Mode) :
    m.start_lib = ok (!m.lazy,{ m with lazy := true }) ∧ m.end_lib = ok (m.lazy,{ m with lazy := false }) := by
  obtain ⟨search,whole,lazy⟩ := m
  cases lazy <;> exact ⟨rfl,rfl⟩

#print axioms finish_exact
#print axioms option_exact
#print axioms keeps_outside
#print axioms operand_exact
#print axioms static_exact
#print axioms markers_exact
end BinaryScope
