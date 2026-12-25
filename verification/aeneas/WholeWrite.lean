import InputCacheIo
import Straight

/-! A write to a cache stores all of its bytes, each at its own offset. -/
open Aeneas Aeneas.Std Result ControlFlow
namespace bald_input_cache_io.WholeWrite
set_option linter.unusedSimpArgs false

abbrev Write (E T : Type) := core.ops.function.FnMut T (Slice Std.U8 × Std.U64) (core.result.Result (Option Std.Usize) E)

/-- What one call says: that it wrote some bytes, that a signal came first, or an error. -/
inductive Answer (E : Type) where
  | wrote (n : Std.Usize)
  | interrupted
  | failed (e : E)

def Answer.count {E : Type} : Answer E → Nat
  | .wrote n => n.val
  | _ => 0

def Answer.result {E : Type} : Answer E → core.result.Result (Option Std.Usize) E
  | .wrote n => .Ok (some n)
  | .interrupted => .Ok none
  | .failed e => .Err e

/-- Another call follows after some bytes or an interruption. -/
def Answer.goes {E : Type} : Answer E → Prop
  | .wrote n => n.val ≠ 0
  | .interrupted => True
  | .failed _ => False

/-- Calls give these answers in order. Each is asked for the bytes that are left, at the offset of the first of them. -/
def Gives {E T : Type} (inst : Write E T) (data : List Std.U8) (start : Nat) : T → Nat → List (Answer E) → Prop
  | _, _, [] => True
  | t, before, a :: more => ∃ t', a.count ≤ data.length - before ∧ Gives inst data start t' (before + a.count) more ∧
      ∀ (rest : Slice Std.U8) (offset : Std.U64), rest.val = data.drop before → offset.val = start + before →
        inst.call_mut t (rest,offset) = ok (a.result,t')

def total {E : Type} (answers : List (Answer E)) : Nat := (answers.map Answer.count).sum

/-- What the answer that ends the write makes of it. No answer does if all bytes are written. -/
def outcome {E : Type} : Option (Answer E) → core.result.Result Bool E
  | none => .Ok true
  | some (.failed e) => .Err e
  | some _ => .Ok false

private theorem one {E T : Type} (inst : Write E T) (data : List Std.U8) (start before : Nat) (fits : start + data.length ≤ Std.U64.max)
    (t : T) (a : Answer E) (more : List (Answer E)) (gives : Gives inst data start t before (a :: more)) (rest : Slice Std.U8) (offset : Std.U64)
    (left : rest.val = data.drop before) (place : offset.val = start + before) (some_ : before < data.length) :
    ∃ t', Gives inst data start t' (before + a.count) more ∧
      (a.goes → ∃ (rest' : Slice Std.U8) (offset' : Std.U64), rest'.val = data.drop (before + a.count) ∧ offset'.val = start + (before + a.count) ∧
        write_whole.write_with_loop.body inst rest offset t = ok (cont (rest',offset',t'))) ∧
      (¬ a.goes → write_whole.write_with_loop.body inst rest offset t = ok (done (outcome (some a)))) := by
  obtain ⟨t',count,next,run⟩ := gives
  have run := run rest offset left place
  have len : rest.val.length = data.length - before := by rw [left,List.length_drop]
  have full : rest.val ≠ [] := by intro none_; rw [none_] at len; simp at len; omega
  cases a with
  | wrote n =>
    simp only [Answer.count] at count next
    refine ⟨t',next,fun go => ?_,fun go => ?_⟩
    · have go : n.val ≠ 0 := go
      obtain ⟨r,cut,is⟩ := Straight.result (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec ⟨n⟩ rest (by simp; omega))
      have wide : (UScalar.cast .U64 n).val = n.val := UScalar.cast_val_mod_pow_greater_numBits_eq .U64 n (by cases System.Platform.numBits_eq <;> simp_all)
      obtain ⟨o,add,wadd,ov⟩ := Straight.plus64 offset (UScalar.cast .U64 n) (by rw [wide,place]; omega)
      refine ⟨r,o,?_,by rw [ov,wide,place]; simp [Answer.count]; omega,?_⟩
      · rw [is.1]; simp [left,Answer.count]
      · obtain ⟨k,more⟩ := Nat.exists_eq_succ_of_ne_zero go
        simp [write_whole.write_with_loop.body,full,run,Answer.result,core.result.Result.Insts.CoreOpsTry.branch,more,cut,add,wadd,lift]
    · have go : n.val = 0 := by simpa [Answer.goes] using go
      simp [write_whole.write_with_loop.body,full,run,Answer.result,outcome,core.result.Result.Insts.CoreOpsTry.branch,go]
  | interrupted =>
    refine ⟨t',next,fun _ => ⟨rest,offset,left,place,?_⟩,fun go => absurd trivial go⟩
    simp [write_whole.write_with_loop.body,full,run,Answer.result,core.result.Result.Insts.CoreOpsTry.branch]
  | failed e =>
    refine ⟨t',next,fun go => go.elim,fun _ => ?_⟩
    simp [write_whole.write_with_loop.body,full,run,Answer.result,outcome,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

private theorem scan {E T : Type} (inst : Write E T) (data : List Std.U8) (start : Nat) (fits : start + data.length ≤ Std.U64.max)
    (last : Option (Answer E)) (stops : ∀ a ∈ last, ¬ a.goes) (answers : List (Answer E)) (t : T) (before : Nat)
    (gives : Gives inst data start t before (answers ++ last.toList)) (goes : ∀ a ∈ answers, a.goes)
    (short : ∀ x y, answers = x ++ y → y ≠ [] → before + total x < data.length)
    (ends : if last.isSome then before + total answers < data.length else before + total answers = data.length)
    (rest : Slice Std.U8) (offset : Std.U64) (left : rest.val = data.drop before) (place : offset.val = start + before) :
    write_whole.write_with_loop inst rest offset t = ok (outcome last) := by
  induction answers generalizing t before rest offset with
  | nil =>
    unfold write_whole.write_with_loop
    rw [loop.eq_def]
    cases last with
    | none =>
      have none_ : rest.val = [] := by rw [left]; simp only [total,List.map_nil,List.sum_nil,Nat.add_zero,Option.isSome_none,Bool.false_eq_true,ite_false] at ends; simp [ends]
      simp [write_whole.write_with_loop.body,none_,outcome]
    | some a =>
      obtain ⟨t',-,-,stop⟩ := one inst data start before fits t a [] gives rest offset left place (by simpa [total] using ends)
      simp only [stop (stops a rfl),bind_ok]
  | cons a more ih =>
    obtain ⟨t',next,go,-⟩ := one inst data start before fits t a (more ++ last.toList) gives rest offset left place
      (by simpa [total] using short [] (a :: more) rfl (by simp))
    obtain ⟨rest',offset',left',place',run⟩ := go (goes a List.mem_cons_self)
    have sum (x : List (Answer E)) : before + a.count + total x = before + total (a :: x) := by simp [total]; omega
    have := ih t' (before + a.count) next (fun x h => goes x (List.mem_cons_of_mem _ h))
      (fun x y split ne => by rw [sum]; exact short (a :: x) y (by rw [split]; rfl) ne) (by rw [sum]; exact ends) rest' offset' left' place'
    rw [← this]
    unfold write_whole.write_with_loop
    rw [loop.eq_def]
    simp only [run,bind_ok]

/-- **Every byte is written at its own offset.** The calls together write `data` from `start` on: each is asked for exactly
the bytes that are left. Short writes and interruptions go on. The write is reported as done only if no byte is left; a call
that writes nothing or fails ends it, as `last`, and is reported. `answers` are the calls before that one. -/
theorem write_exact {E T : Type} (inst : Write E T) (data : Slice Std.U8) (start : Std.U64) (fits : start.val + data.val.length ≤ Std.U64.max)
    (t : T) (answers : List (Answer E)) (last : Option (Answer E)) (gives : Gives inst data.val start.val t 0 (answers ++ last.toList))
    (goes : ∀ a ∈ answers, a.goes) (stops : ∀ a ∈ last, ¬ a.goes)
    (short : ∀ x y, answers = x ++ y → y ≠ [] → total x < data.val.length)
    (ends : if last.isSome then total answers < data.val.length else total answers = data.val.length) :
    write_whole.write_with inst data start t = ok (outcome last) :=
  scan inst data.val start.val fits last stops answers t 0 gives goes (by simpa using short) (by simpa using ends) data start (by simp) (by simp)

#print axioms write_exact
end bald_input_cache_io.WholeWrite
