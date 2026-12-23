import DriverOptions
import IteratorStream
import Straight
import CliText

/-! A command line splits into options with the words they own, for any count of owned words. The words after
a free `--` are in no group. -/
open Aeneas Aeneas.Std Result ControlFlow bald_driver_options CliText
namespace OptionGroups
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local implicit_reducible] Str

theorem turn {A B : Type} {f : A → Result (ControlFlow A B)} {a b : A} (step : f a = ok (cont b)) :
    loop f a = loop f b := by rw [loop.eq_def,step]; simp only [bind_ok]

theorem leave {A B : Type} {f : A → Result (ControlFlow A B)} {a : A} {b : B} (step : f a = ok (done b)) :
    loop f a = ok b := by rw [loop.eq_def,step]; simp only [bind_ok]

abbrev Group := Std.Str × List Std.Str

/-- The options of a command line, where `count` gives the words that one owns. -/
def groups (count : Std.Str → Option Std.Str → Std.Usize) : List Std.Str → List Group
  | [] => []
  | head :: rest =>
    if head = toStr "--" then []
    else (head,rest.take (count head rest.head?).val) :: groups count (rest.drop (count head rest.head?).val)
termination_by words => words.length
decreasing_by simp

abbrev next {σ : Type} [Foreign σ] :=
  @scan.Options.Insts.CoreIterTraitsIteratorIteratorPairSharedArgStrSharedASliceSharedArgStr.next σ _

theorem below {T : Type} (s : Slice T) (i : Std.Usize) (b : T) (rest : List T) (tail : s.val.drop i.val = b :: rest) :
    i.val + rest.length + 1 = s.val.length ∧ i < Slice.len s ∧ Slice.index_usize s i = ok b := by
  have long := congrArg List.length tail
  have found := congrArg List.head? tail
  rw [List.length_drop,List.length_cons] at long
  rw [List.head?_drop,List.head?_cons] at found
  have l : (Slice.len s).val = s.val.length := rfl
  refine ⟨by omega,by rw [UScalar.lt_equiv,l]; omega,by simp [Slice.index_usize,found]⟩

private theorem peek (args : Slice Std.Str) (i : Std.Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice _) args i = ok (args.val.drop i.val).head? := by
  rw [List.head?_drop]
  simp [core.slice.Slice.get]

variable {σ : Type} [Foreign σ] (count : Driver → Std.Str → Option Std.Str → Std.Usize)
    (counts : ∀ d w n, scan.operand_count d w n = ok (count d w n))

/-- After the last word there is no option and the cursor stays. -/
theorem next_end (o : scan.Options) (tail : o.args.val.drop o.at.val = []) : next o = ok (none,o) := by
  simp [next,scan.Options.Insts.CoreIterTraitsIteratorIteratorPairSharedArgStrSharedASliceSharedArgStr.next,peek,tail]

theorem next_stop (o : scan.Options) (rest : List Std.Str) (tail : o.args.val.drop o.at.val = toStr "--" :: rest) :
    next o = ok (none,{ o with «at» := Slice.len o.args }) := by
  simp [next,scan.Options.Insts.CoreIterTraitsIteratorIteratorPairSharedArgStrSharedASliceSharedArgStr.next,peek,tail]

include counts in
/-- An option with the words after it that it owns, or fewer if the command line ends. -/
theorem next_option (o : scan.Options) (head : Std.Str) (rest : List Std.Str) (tail : o.args.val.drop o.at.val = head :: rest)
    (free : head ≠ toStr "--") :
    ∃ values i, next o = ok (some (head,values),{ o with «at» := i }) ∧
      values.val = rest.take (count o.driver head rest.head?).val ∧
      i.val = o.at.val + 1 + min (count o.driver head rest.head?).val rest.length ∧
      o.args.val.drop i.val = rest.drop (count o.driver head rest.head?).val := by
  obtain ⟨long,-,-⟩ := below o.args o.at head rest tail
  have limit := o.args.property
  have l : (Slice.len o.args).val = o.args.val.length := rfl
  obtain ⟨j,add,addw,jv⟩ := Straight.plusSize o.at 1#usize (by simpa using (by omega : o.at.val + 1 ≤ Std.Usize.max))
  have jv : j.val = o.at.val + 1 := by simpa using jv
  have after : o.args.val.drop j.val = rest := by rw [jv,← List.drop_drop,tail]; rfl
  generalize hn : count o.driver head rest.head? = n
  obtain ⟨m,sub,subw,mv⟩ := Straight.minusSize (Slice.len o.args) j (by rw [l]; omega)
  have least : (core.cmp.impls.OrdUsize.min n m).val = min n.val rest.length := by
    have mv : m.val = rest.length := by rw [mv,l]; omega
    rw [← mv]
    unfold core.cmp.impls.OrdUsize.min
    split <;> scalar_tac
  obtain ⟨e,sum,sumw,ev⟩ := Straight.plusSize j (core.cmp.impls.OrdUsize.min n m) (by rw [least]; omega)
  rw [least] at ev
  have le : j.val ≤ e.val := by omega
  have fits : e.val ≤ o.args.val.length := by omega
  obtain ⟨values,cut,vv,-⟩ := Straight.result (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨j,e⟩ o.args le fits)
  refine ⟨values,e,?_,?_,by omega,?_⟩
  · have copied : core.option.Option.copied (Shared0T.Insts.CoreMarkerCopy Std.Str) rest.head? = ok rest.head? := by
      cases rest <;> rfl
    simp only [next,scan.Options.Insts.CoreIterTraitsIteratorIteratorPairSharedArgStrSharedASliceSharedArgStr.next,peek,tail,
      List.head?_cons,bind_ok,core.option.Try.branch,core.str.traits.PartialEqStr.eq,free,decide_false,Bool.false_eq_true,ite_false,
      add,addw,lift,after,copied,counts,hn,bald_driver_option_bounds.value_range,sub,subw,sum,sumw,core.slice.index.Slice.index,cut]
  · rw [vv,List.slice,after,ev,Nat.add_sub_cancel_left]
    by_cases full : n.val ≤ rest.length
    · rw [Nat.min_eq_left full]
    · rw [Nat.min_eq_right (by omega),List.take_length,List.take_of_length_le (by omega)]
  · rw [ev,← List.drop_drop,after]
    by_cases full : n.val ≤ rest.length
    · rw [Nat.min_eq_left full]
    · rw [Nat.min_eq_right (by omega),List.drop_length,List.drop_eq_nil_of_le (by omega)]

end OptionGroups

open OptionGroups
#print axioms next_option
