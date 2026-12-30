import LiteralText
import OptionGroups

/-! GNU's emulation is the last one that an option selects. A word that another option owns selects none, and a
final `-m` without a name is told apart from an empty name. -/
open Aeneas Aeneas.Std Result ControlFlow bald_driver_options CliText OptionGroups
open core.str.pattern
namespace EmulationScan
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local implicit_reducible] Str

/-- What each option selects, in order. -/
def selections (count : Std.Str → Option Std.Str → Std.Usize) (picks : Std.Str → Option Std.Str → Option scan.EmulationOption)
    (words : List Std.Str) : List scan.EmulationOption :=
  (groups count words).filterMap fun g => picks g.1 g.2.head?

def selector (w : Std.Str) : Bool := (bytes (toStr "-m")).isPrefixOf (bytes w)

variable (count : Std.Str → Option Std.Str → Std.Usize) (picks : Std.Str → Option Std.Str → Option scan.EmulationOption)
    (marked : ∀ w v e, picks w v = some e → selector w = true)

private theorem selections_cons (w : Std.Str) (rest : List Std.Str) (free : w ≠ toStr "--") :
    selections count picks (w :: rest) =
      (picks w (rest.take (count w rest.head?).val).head?).toList ++ selections count picks (rest.drop (count w rest.head?).val) := by
  simp only [selections]
  rw [groups,ite_eq_right free,List.filterMap_cons]
  cases picks w (rest.take (count w rest.head?).val).head? <;> rfl

include marked in
private theorem silent (words : List Std.Str) (none_ : ∀ w ∈ words, selector w = false) : selections count picks words = [] := by
  induction n : words.length using Nat.strongRecOn generalizing words with
  | _ n ih =>
    cases words with
    | nil => simp [selections,groups]
    | cons w rest =>
      by_cases stop : w = toStr "--"
      · simp [selections,groups,stop]
      rw [selections_cons count picks w rest stop,ih _ (by rw [← n]; simp) _ (fun v h => none_ v (List.mem_cons_of_mem _ (List.mem_of_mem_drop h))) rfl]
      cases e : picks w (rest.take (count w rest.head?).val).head? with
      | none => rfl
      | some v => have no := none_ w (by simp); rw [marked _ _ _ e] at no; cases no

include marked in
/-- Words after the one that follows the last selector have no effect. -/
private theorem truncated (words : List Std.Str) (m : Nat) (none_ : ∀ w ∈ words.drop (m + 1), selector w = false) :
    selections count picks (words.take (m + 2)) = selections count picks words := by
  induction n : words.length using Nat.strongRecOn generalizing words m with
  | _ n ih =>
    cases words with
    | nil => rfl
    | cons w rest =>
      rw [show m + 2 = m + 1 + 1 from rfl,List.take_succ_cons]
      by_cases stop : w = toStr "--"
      · simp [selections,groups,stop]
      have head : (rest.take (m + 1)).head? = rest.head? := by cases rest <;> rfl
      have value (k : Nat) : ((rest.take (m + 1)).take k).head? = (rest.take k).head? := by cases rest <;> cases k <;> rfl
      rw [selections_cons count picks w _ stop,selections_cons count picks w _ stop,head,value]
      congr 1
      rw [List.drop_succ_cons] at none_
      generalize (count w rest.head?).val = k
      rw [List.drop_take]
      rcases Nat.lt_or_ge k m with less | more
      · have next := ih (rest.drop k).length (by rw [← n]; simp) (rest.drop k) (m - k - 1) (by
          rw [List.drop_drop,show k + (m - k - 1 + 1) = m by omega]; exact none_) rfl
        rwa [show m - k - 1 + 2 = m + 1 - k by omega] at next
      · have quiet : ∀ w ∈ rest.drop k, selector w = false := fun v h => none_ v (by
          rw [show k = m + (k - m) by omega,← List.drop_drop] at h
          exact List.mem_of_mem_drop h)
        rw [silent count picks marked _ quiet,silent count picks marked _ (fun v h => quiet v (List.mem_of_mem_take h))]

variable {σ : Type} [Foreign σ] (all : Driver → Std.Str → Option Std.Str → Std.Usize)
    (counts : ∀ d w n, scan.operand_count d w n = ok (all d w n))

/-- What the option at a position selects. -/
private def chosen (args : List Std.Str) (p : Std.Usize) : Option scan.EmulationOption :=
  match args.drop p.val with
  | [] => none
  | w :: rest => if w = toStr "--" then none else picks w (rest.take (all .Gnu w rest.head?).val).head?

/-- What the words of a command select. Text that is no UTF-8 can't be split, so nothing holds for all words. -/
def Picks (words : List Std.Str) : Prop := ∀ w ∈ words, ∀ values : Slice Std.Str,
  scan.EmulationOption.from_group .Gnu (w,values) = ok (picks w values.val.head?)

include counts in
private theorem walk (stop : Std.Usize) (args : Slice Std.Str) (reads : Picks picks args.val) (full : stop.val = args.val.length) (a : Std.Usize) (last : Option Std.Usize)
    (inside : a.val ≤ args.val.length) (was : ∀ p ∈ last, (chosen picks all args.val p).isSome) :
    ∃ r : Option Std.Usize, scan.gnu_emulation_option_loop stop args a last = ok r ∧
      r.bind (chosen picks all args.val) = ((selections (all .Gnu) picks (args.val.drop a.val)).getLast?).or (last.bind (chosen picks all args.val)) ∧
      ∀ p ∈ r, (chosen picks all args.val p).isSome := by
  have l : (Slice.len args).val = args.val.length := rfl
  induction n : args.val.length - a.val using Nat.strongRecOn generalizing a last with
  | _ n ih =>
    cases tail : args.val.drop a.val with
    | nil =>
      have short := congrArg List.length tail
      rw [List.length_drop,List.length_nil] at short
      refine ⟨last,leave ?_,by simp [selections,groups],was⟩
      simp only [scan.gnu_emulation_option_loop.body,show ¬ a < stop by rw [UScalar.lt_equiv]; omega,ite_false]
    | cons w rest =>
      have long := congrArg List.length tail
      rw [List.length_drop,List.length_cons] at long
      have go : a < stop := by rw [UScalar.lt_equiv]; omega
      by_cases ends : w = toStr "--"
      · subst ends
        have step : scan.selects_emulation args a = ok (false,Slice.len args) := by
          unfold scan.selects_emulation
          rw [show scan.Options.Insts.CoreIterTraitsIteratorIteratorPairSharedArgStrSharedASliceSharedArgStr.next _ = _ from
            next_stop (scan.Options.mk args a .Gnu) rest tail]
          simp
        obtain ⟨r,run,is,ok_⟩ := ih (args.val.length - (Slice.len args).val) (by omega) (Slice.len args) last (by omega) was rfl
        rw [l,List.drop_length] at is
        refine ⟨r,(turn ?_).trans run,by rw [is]; simp [selections,groups],ok_⟩
        simp only [scan.gnu_emulation_option_loop.body,go,ite_true,step,bind_ok,uncurry,Bool.false_eq_true,ite_false]
      obtain ⟨values,k,step,vv,kv,after_⟩ := next_option all counts (scan.Options.mk args a .Gnu) w rest tail ends
      simp only at step vv kv after_
      have step : scan.selects_emulation args a = ok ((picks w values.val.head?).isSome,k) := by
        unfold scan.selects_emulation
        rw [show scan.Options.Insts.CoreIterTraitsIteratorIteratorPairSharedArgStrSharedASliceSharedArgStr.next _ = _ from step]
        simp [reads w (List.mem_of_mem_drop (i := a.val) (by simp [tail])),core.option.Option.is_some]
      have here : chosen picks all args.val a = picks w values.val.head? := by rw [chosen,tail]; simp [ends,vv]
      rw [selections_cons (all .Gnu) picks w rest ends,← vv]
      cases pick : picks w values.val.head? with
      | none =>
        obtain ⟨r,run,is,ok_⟩ := ih (args.val.length - k.val) (by omega) k last (by omega) was rfl
        rw [after_] at is
        refine ⟨r,(turn ?_).trans run,by rw [is]; simp,ok_⟩
        simp only [scan.gnu_emulation_option_loop.body,go,ite_true,step,pick,Option.isSome_none,bind_ok,uncurry,Bool.false_eq_true,ite_false]
      | some e =>
        obtain ⟨r,run,is,ok_⟩ := ih (args.val.length - k.val) (by omega) k (some a) (by omega) (by simp [here,pick]) rfl
        rw [after_] at is
        refine ⟨r,(turn ?_).trans run,?_,ok_⟩
        · simp only [scan.gnu_emulation_option_loop.body,go,ite_true,step,pick,Option.isSome_some,bind_ok,uncurry]
        · rw [is]
          simp only [Option.bind_some,here,pick,Option.toList_some,List.singleton_append,List.getLast?_cons]
          cases (selections (all .Gnu) picks (rest.drop (all .Gnu w rest.head?).val)).getLast? <;> simp

include counts marked in
/-- The shipped function gives the last selection of the whole command line, for any words. -/
theorem last_selection (args : Slice Std.Str) (reads : Picks picks args.val) (small : args.val.length < Std.Usize.max) :
    scan.gnu_emulation_option args = ok (selections (all .Gnu) picks args.val).getLast? := by
  have l : (Slice.len args).val = args.val.length := rfl
  obtain ⟨r,it,found,last,-,-⟩ := core.slice.iter.IteratorSliceIter.rposition.spec
    scan.gnu_emulation_option.closure.Insts.CoreOpsFunctionFnMutTupleShared1Shared2StrBool ()
    (core.slice.iter.Iter.Insts.CoreIterTraitsExact_sizeExactSizeIteratorSharedT Std.Str)
    (core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT Std.Str) selector ⟨args,0⟩ (fun x _ => by
      change scan.gnu_emulation_option.closure.Insts.CoreOpsFunctionFnMutTupleShared1Shared2StrBool.call_mut () x = _
      simp only [scan.gnu_emulation_option.closure.Insts.CoreOpsFunctionFnMutTupleShared1Shared2StrBool.call_mut,starts,bind_ok]
      rfl)
  rw [List.drop_zero] at last
  cases r with
  | none =>
    have none_ : ∀ w ∈ args.val, selector w = false := last
    rw [silent (all .Gnu) picks marked args.val none_]
    simp only [scan.gnu_emulation_option,core.slice.Slice.iter,bind_ok]
    rw [found]
    simp [core.option.Try.branch,core.option.FromResidual.from_residual]
  | some i =>
    obtain ⟨before,w,later,shape,at_,-,none_⟩ := last
    have il : i.val < args.val.length := by rw [shape]; simp; omega
    obtain ⟨e,end_,ev⟩ : ∃ e : Std.Usize, core.cmp.impls.OrdUsize.min (core.num.Usize.saturating_add i 2#usize) (Slice.len args) = e ∧
        e.val = min (i.val + 2) args.val.length := by
      refine ⟨_,rfl,?_⟩
      have sat : (core.num.Usize.saturating_add i 2#usize).val = min Std.Usize.max (i.val + 2) := by
        have fits : min Std.Usize.max (i.val + 2) < 2 ^ System.Platform.numBits := by
          have : Std.Usize.max = 2 ^ System.Platform.numBits - 1 := by simp [Std.Usize.max,Std.Usize.numBits]
          have := Nat.two_pow_pos System.Platform.numBits
          omega
        refine (BitVec.toNat_ofNat _ _).trans ?_
        rw [show UScalar.max .Usize = Std.Usize.max by scalar_tac]
        exact Nat.mod_eq_of_lt fits
      unfold core.cmp.impls.OrdUsize.min
      split <;> rename_i h <;> rw [UScalar.lt_equiv,sat,l] at h <;> first | (rw [sat]; omega) | (rw [l]; omega)
    obtain ⟨cut,took,cv,-⟩ := Straight.result (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨e⟩ args (by
      change e.val ≤ args.val.length; omega))
    have cv : cut.val = args.val.take (i.val + 2) := by
      rw [cv]; simp only [List.slice,List.drop_zero,Nat.sub_zero,ev]
      rw [← List.take_take,List.take_length]
    have same : selections (all .Gnu) picks cut.val = selections (all .Gnu) picks args.val := by
      rw [cv]
      refine truncated (all .Gnu) picks marked args.val i.val ?_
      rw [shape,at_,show before.length + 1 = (before ++ [w]).length by simp,show before ++ w :: later = (before ++ [w]) ++ later by simp,List.drop_left]
      exact none_
    have cl : e.val = cut.val.length := by rw [cv,List.length_take,ev]
    obtain ⟨r,run,is,some_⟩ := walk picks all counts e cut (fun w m => reads w (List.mem_of_mem_take (cv ▸ m))) cl 0#usize none (Nat.zero_le _) (by simp)
    rw [show (0#usize : Std.Usize).val = 0 from rfl,List.drop_zero,same] at is
    simp only [Option.bind_none,Option.or_none] at is
    rw [← is]
    have start : scan.gnu_emulation_option args = (do
        let cf ← core.option.Try.branch r
        match cf with
        | .Continue p => do
          let (o,_) ← next (scan.Options.mk cut p .Gnu)
          let cf2 ← core.option.Try.branch o
          match cf2 with
          | .Continue g => scan.EmulationOption.from_group .Gnu g
          | .Break residual => core.option.FromResidual.from_residual scan.EmulationOption residual
        | .Break residual => core.option.FromResidual.from_residual scan.EmulationOption residual) := by
      simp only [scan.gnu_emulation_option,core.slice.Slice.iter,bind_ok]
      rw [found]
      simp only [bind_ok,uncurry,core.option.Try.branch,lift,end_,core.slice.index.Slice.index,took,run]
      rfl
    rw [start]
    cases r with
    | none => simp [core.option.Try.branch,core.option.FromResidual.from_residual]
    | some p =>
      have yes := some_ p rfl
      rw [Option.bind_some]
      unfold chosen at yes ⊢
      cases tail : cut.val.drop p.val with
      | nil => simp [tail] at yes
      | cons v rest =>
        by_cases ends : v = toStr "--"
        · simp [tail,ends] at yes
        obtain ⟨values,k,step,vv,-,-⟩ := next_option all counts (scan.Options.mk cut p .Gnu) v rest tail ends
        simp only [core.option.Try.branch,bind_ok]
        rw [step]
        simp [core.option.Try.branch,reads v (List.mem_of_mem_take (i := i.val + 2) (cv ▸ List.mem_of_mem_drop (i := p.val) (by simp [tail]))),ends,vv]

end EmulationScan

-- Outside of the variables above.
namespace EmulationScan
open core.str.pattern
set_option linter.unusedSimpArgs false

/-- `-m` and `-o` take a word. -/
def example_count (w : Std.Str) : Std.Usize := if w = toStr "-m" ∨ w = toStr "-o" then 1#usize else 0#usize

local instance : Foreign Unit where
  function0 _ w _ := ok (example_count w)
  function1 _ := ok 1#usize

def example_picks (w : Std.Str) (v : Option Std.Str) : Option scan.EmulationOption :=
  if w = toStr "-m" then some (v.elim .Missing .Named) else
    if bytes (toStr "-m") <+: bytes w then some (.Named (Str.dropBytes w 2)) else none

/-- `-m elf_i386 -o -m a.o`: the second `-m` is the name of the output. -/
theorem selection_example :
    scan.gnu_emulation_option (.from [toStr "-m",toStr "elf_i386",toStr "-o",toStr "-m",toStr "a.o"] (by simp; scalar_tac)) =
      ok (some (.Named (toStr "elf_i386"))) := by
  have elf : Driver.Insts.CoreCmpPartialEqDriver.eq .Gnu .Elf = ok false := by
    simp [Driver.Insts.CoreCmpPartialEqDriver.eq,Discriminant.read_discriminant,Driver.read_discriminant]
  have mingw : Driver.Insts.CoreCmpPartialEqDriver.eq .Gnu .Mingw = ok false := by
    simp [Driver.Insts.CoreCmpPartialEqDriver.eq,Discriminant.read_discriminant,Driver.read_discriminant]
  have at_ (s : Std.Str) (i : Std.Usize) : (show Slice Std.U8 from s)[i]? = (Slice.val s)[i.val]? := rfl
  have v1 : Slice.val (toStr "-o") = [45#u8,111#u8] := by decide +kernel
  have v2 : Slice.val (toStr "a.o") = [97#u8,46#u8,111#u8] := by decide +kernel
  have v3 : Slice.val (toStr "elf_i386") = [101#u8,108#u8,102#u8,95#u8,105#u8,51#u8,56#u8,54#u8] := by decide +kernel
  have joined1 : bald_args_spelling.scan.joined_emulation (toStr "-o") = ok none := by
    exact (Straight.pass (rfl : core.str.Str.as_bytes _ = ok _) _).trans (by simp [Slice.index_usize,UScalar.le_equiv,at_,v1]; rfl)
  have joined2 : bald_args_spelling.scan.joined_emulation (toStr "a.o") = ok none := by
    exact (Straight.pass (rfl : core.str.Str.as_bytes _ = ok _) _).trans (by simp [Slice.index_usize,UScalar.le_equiv,at_,v2]; rfl)
  have joined3 : bald_args_spelling.scan.joined_emulation (toStr "elf_i386") = ok none := by
    exact (Straight.pass (rfl : core.str.Str.as_bytes _ = ok _) _).trans (by simp [Slice.index_usize,UScalar.le_equiv,at_,v3]; rfl)
  have others : ¬ bytes (toStr "-m") <+: bytes (toStr "-o") ∧ ¬ bytes (toStr "-m") <+: bytes (toStr "a.o") ∧
      ¬ bytes (toStr "-m") <+: bytes (toStr "elf_i386") := by decide +kernel
  rw [last_selection example_picks ?_ (fun _ w _ => example_count w) (fun _ _ _ => rfl) _ ?_ (by simp; scalar_tac)]
  · simp [selections,groups,example_count,example_picks,LiteralText.toStr_inj,others]
  · intro w v e h
    unfold example_picks at h
    unfold selector
    split at h
    · rename_i is; rw [is]; decide +kernel
    · split at h
      · rename_i is; exact List.isPrefixOf_iff_prefix.mpr is
      · cases h
  · unfold Picks
    simp only [Slice.from_val,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    refine ⟨?_,?_,?_,?_,?_⟩ <;> intro values <;> cases e : values.val.head? <;>
      simp [scan.EmulationOption.from_group,core.slice.Slice.first,e,example_picks,LiteralText.toStr_inj,others,
        elf,mingw,joined1,joined2,joined3,core.option.Try.branch,core.option.FromResidual.from_residual]

end EmulationScan

open EmulationScan
#print axioms last_selection
#print axioms selection_example
