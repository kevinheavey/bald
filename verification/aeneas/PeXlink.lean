import ArgsPeCompat
import CliText
import LiteralText
import Straight

/-! `--Xlink` of the MinGW driver hands one word to the COFF linker as it is. -/
open Aeneas Aeneas.Std Result bald_args_pe_compat
open CliText
namespace PeXlink
variable {σ : Type} [Foreign σ]
set_option linter.unusedSimpArgs false

abbrev Pe := bald_args_pe.PeArgs

/-- The word is forwarded, unless it is empty. -/
def forwards (word : Str) (action : MingwAction) : Prop :=
  if bytes word = [] then action = .Handled else ∃ text, Str.Insts.AllocBorrowToOwnedString.to_owned word = ok text ∧ action = .Xlink text

/-- The only setting that changes is the first GNU option seen, which is kept for diagnostics. -/
def noted (before after : Pe) : Prop := ∃ first, after = {before with gnu_pe_option := first} ∧ (before.gnu_pe_option ≠ none → first = before.gnu_pe_option)

variable {I : Type} (next : core.ops.function.FnMut I Unit (Option Str))

private theorem eats (s l : Str) (rest : List Std.U8) (h : bytes s = bytes l ++ rest) :
    ∃ t, core.str.Str.strip_prefix core.str.pattern.PatternStr s l = ok (some t) ∧ bytes t = rest := by
  have p : (Slice.val l).isPrefixOf (Slice.val s) = true := List.isPrefixOf_iff_prefix.mpr ⟨rest,h.symm⟩
  refine ⟨Str.dropBytes s (Slice.val l).length,by simp [core.str.Str.strip_prefix,core.str.pattern.width,p],?_⟩
  have : bytes (Str.dropBytes s (Slice.val l).length) = (bytes s).drop (Slice.val l).length := by simp [bytes,Str.dropBytes]
  rw [this,h]; simp

/-- What follows the dashes of either spelling. -/
private theorem undashed (arg : Str) (rest : List Std.U8) (h : bytes arg = bytes (toStr "--") ++ rest ∨ bytes arg = 45#u8 :: rest)
    (first : rest.head? = some 88#u8) : ∃ o1 t, bytes t = rest ∧
    core.str.Str.strip_prefix core.str.pattern.PatternChar arg '-' = ok o1 ∧
    ((core.str.Str.strip_prefix core.str.pattern.PatternStr arg (toStr "--") = ok (some t)) ∨
      (core.str.Str.strip_prefix core.str.pattern.PatternStr arg (toStr "--") = ok none ∧ o1 = some t)) := by
  have dash : core.str.pattern.character '-' = [45#u8] := by decide +kernel
  have two : bytes (toStr "--") = [45#u8,45#u8] := by decide +kernel
  have one := CliText.stripByte arg '-' 45#u8 dash
  rcases h with h | h
  · obtain ⟨t,run,is⟩ := eats arg (toStr "--") rest h
    exact ⟨_,t,is,one,.inl run⟩
  · refine ⟨_,Str.dropBytes arg 1,?_,one,.inr ⟨?_,by simp [h]⟩⟩
    · have : bytes (Str.dropBytes arg 1) = (bytes arg).drop 1 := by simp [bytes,Str.dropBytes]
      rw [this,h]; rfl
    · have no : (Slice.val (toStr "--")).isPrefixOf (Slice.val arg) = false := by
        rw [show Slice.val (toStr "--") = [45#u8,45#u8] from two,show Slice.val arg = 45#u8 :: rest from h]
        cases rest with
        | nil => simp at first
        | cons b bs => simp at first; subst first; rfl
      simp [core.str.Str.strip_prefix,core.str.pattern.width,no]

private theorem divided (s : Str) : ∃ parts, bald_args_pe.split_value s '=' = ok parts ∧
    (∀ word : Str, bytes s = bytes (toStr "Xlink") ++ 61#u8 :: bytes word → parts = (toStr "Xlink",some word)) ∧
    (s = toStr "Xlink" → parts = (toStr "Xlink",none)) := by
  have eq : core.str.pattern.character '=' = [61#u8] := by decide +kernel
  obtain ⟨v,run,is⟩ := CliText.split s '=' 61#u8 eq
  have x : bytes (toStr "Xlink") = [88#u8,108#u8,105#u8,110#u8,107#u8] := by decide +kernel
  unfold bald_args_pe.split_value
  refine ⟨v.elim (s,none) fun p => (p.1,some p.2),?_,?_,?_⟩
  · rw [run]; refine (bind_tc_ok _ _).trans ?_; cases v <;> rfl
  · intro word h
    rw [h,x] at is
    simp [partition] at is
    obtain ⟨a,b,rfl,left,right⟩ := is
    change (a,some b) = _
    rw [show a = toStr "Xlink" from same.mpr (left.trans x.symm),show b = word from same.mpr right]
  · rintro rfl
    rw [x] at is
    simp [partition] at is
    subst is; rfl

/-- The word goes on whether it was joined or taken. -/
private theorem forwarded (joined : Option Str) (word : Str) (valid : (Str.utf8 word).IsValidUTF8) (state rest : I) (pe : Pe)
    (source : joined = some word ∨ joined = none ∧ next.call_mut state () = ok (some word,rest)) :
    ∃ action, mingw_word next (toStr "Xlink") joined state pe = ok (.Ok (some action),pe) ∧ forwards word action := by
  obtain ⟨text,own,_⟩ := Str.owned_borrow word valid
  have empty : core.str.Str.is_empty word = ok (bytes word).isEmpty := rfl
  by_cases none_ : bytes word = []
  · refine ⟨.Handled,?_,by simp [forwards,none_]⟩
    rcases source with rfl | ⟨rfl,takes⟩
    · simp [mingw_word,LiteralText.toStr_inj,empty,none_,core.cmp.impls.PartialEqShared.ne]
    · simp only [mingw_word,core.str.traits.PartialEqStr.eq,LiteralText.toStr_inj,bind_ok]
      refine (Straight.pass takes _).trans ?_
      simp [core.option.Option.ok_or_else,core.result.Result.Insts.CoreOpsTry.branch,core.cmp.impls.PartialEqShared.ne,empty,none_]
  · refine ⟨.Xlink text,?_,by simp [forwards,none_,own]⟩
    rcases source with rfl | ⟨rfl,takes⟩
    · simp [mingw_word,LiteralText.toStr_inj,empty,none_,own,core.cmp.impls.PartialEqShared.ne]
    · simp only [mingw_word,core.str.traits.PartialEqStr.eq,LiteralText.toStr_inj,bind_ok]
      refine (Straight.pass takes _).trans ?_
      simp [core.option.Option.ok_or_else,core.result.Result.Insts.CoreOpsTry.branch,core.cmp.impls.PartialEqShared.ne,empty,none_,own]

/-- The whole option, from what its dashes and its equals sign leave. -/
private theorem whole (arg word : Str) (valid : (Str.utf8 word).IsValidUTF8) (state rest : I) (pe : Pe) (joined : Option Str)
    (source : joined = some word ∨ joined = none ∧ next.call_mut state () = ok (some word,rest))
    (o1 : Option Str) (t : Str) (one : core.str.Str.strip_prefix core.str.pattern.PatternChar arg '-' = ok o1)
    (two : (core.str.Str.strip_prefix core.str.pattern.PatternStr arg (toStr "--") = ok (some t)) ∨
      (core.str.Str.strip_prefix core.str.pattern.PatternStr arg (toStr "--") = ok none ∧ o1 = some t))
    (parts : bald_args_pe.split_value t '=' = ok (toStr "Xlink",joined)) :
    ∃ action after, mingw_action next arg true state pe = ok (.Ok (some action),after) ∧ forwards word action ∧ noted pe after := by
  obtain ⟨action,run,goes⟩ := forwarded next joined word valid state rest pe source
  cases old : pe.gnu_pe_option with
  | none =>
    suffices ∃ text, mingw_action next arg true state pe = ok (.Ok (some action),{pe with gnu_pe_option := some text}) from by
      obtain ⟨text,h⟩ := this
      exact ⟨action,_,h,goes,some text,rfl,fun n => absurd old n⟩
    unfold mingw_action
    rcases two with two | ⟨two,rfl⟩ <;>
      simp only [one,two,bind_ok] <;>
      (apply Exists.intro
       refine (Straight.pass parts _).trans ((Straight.pass run _).trans ((Straight.pass rfl _).trans ?_))
       simp only [core.option.Option.is_some,core.option.Option.is_none,old,Option.isSome,Option.isNone,ite_true]
       exact (Straight.pass rfl _).trans ((Straight.pass rfl _).trans ((Straight.pass rfl _).trans ((Straight.pass rfl _).trans rfl))))
  | some first =>
    refine ⟨action,pe,?_,goes,pe.gnu_pe_option,rfl,fun _ => rfl⟩
    unfold mingw_action
    rcases two with two | ⟨two,rfl⟩ <;>
      simp [one,two,parts,run,core.result.Result.Insts.CoreOpsTry.branch,core.option.Option.is_some,core.option.Option.is_none,old]

/-- A joined word leaves the next argument alone: the reader of arguments is never called, so it may be any function. -/
theorem joined_exact (arg word : Str) (dash : arg.val = (toStr "--Xlink=").val ++ word.val ∨ arg.val = (toStr "-Xlink=").val ++ word.val)
    (valid : (Str.utf8 word).IsValidUTF8) (state : I) (pe : Pe) :
    ∃ action after, mingw_action next arg true state pe = ok (.Ok (some action),after) ∧ forwards word action ∧ noted pe after := by
  obtain ⟨o1,t,is,one,two⟩ := undashed arg (bytes (toStr "Xlink") ++ 61#u8 :: bytes word) (by
    have a : (toStr "--Xlink=").val = bytes (toStr "--") ++ bytes (toStr "Xlink") ++ [61#u8] := by decide +kernel
    have b : (toStr "-Xlink=").val = 45#u8 :: bytes (toStr "Xlink") ++ [61#u8] := by decide +kernel
    rcases dash with h | h
    · left; rw [show bytes arg = _ from h,a]; simp
    · right; rw [show bytes arg = _ from h,b]; simp) (by
    rw [show bytes (toStr "Xlink") = 88#u8 :: [108#u8,105#u8,110#u8,107#u8] by decide +kernel]; rfl)
  obtain ⟨parts,cut,joined,_⟩ := divided t
  rw [joined word is] at cut
  exact whole next arg word valid state state pe (some word) (.inl rfl) o1 t one two cut

/-- A bare option takes exactly the next argument. -/
theorem separate_exact (arg word : Str) (bare : arg = toStr "--Xlink" ∨ arg = toStr "-Xlink") (valid : (Str.utf8 word).IsValidUTF8)
    (state rest : I) (takes : next.call_mut state () = ok (some word,rest)) (pe : Pe) :
    ∃ action after, mingw_action next arg true state pe = ok (.Ok (some action),after) ∧ forwards word action ∧ noted pe after := by
  obtain ⟨o1,t,is,one,two⟩ := undashed arg (bytes (toStr "Xlink")) (by
    rcases bare with rfl | rfl
    · left; decide +kernel
    · right; decide +kernel) (by decide +kernel)
  obtain ⟨parts,cut,_,alone⟩ := divided t
  rw [alone (CliText.same.mpr is)] at cut
  exact whole next arg word valid state rest pe none (.inr ⟨rfl,takes⟩) o1 t one two cut

/-- The next word of a list. -/
def pop : core.ops.function.FnMut (List Str) Unit (Option Str) where
  FnOnceInst := { call_once := fun l _ => ok l.head? }
  call_mut := fun l _ => ok (l.head?,l.tail)

/-- `-Xlink=/debug` -/
theorem joined_example (pe : Pe) : ∃ action after, mingw_action pop (toStr "-Xlink=/debug") true [] pe = ok (.Ok (some action),after) ∧
    forwards (toStr "/debug") action ∧ noted pe after :=
  joined_exact pop _ (toStr "/debug") (.inr (by decide +kernel)) (by decide +kernel) [] pe

/-- `--Xlink /debug a.o` -/
theorem separate_example (pe : Pe) : ∃ action after, mingw_action pop (toStr "--Xlink") true [toStr "/debug",toStr "a.o"] pe = ok (.Ok (some action),after) ∧
    forwards (toStr "/debug") action ∧ noted pe after :=
  separate_exact pop _ (toStr "/debug") (.inl rfl) (by decide +kernel) _ [toStr "a.o"] rfl pe

#print axioms joined_exact
#print axioms separate_exact
#print axioms joined_example
#print axioms separate_example
end PeXlink
