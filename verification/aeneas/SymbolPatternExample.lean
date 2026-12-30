import RunForward
import SymbolPatternRead

/-! Patterns and names for which the assumptions of the proofs about patterns hold together. -/
open Aeneas Aeneas.Std Result bald_symbol_pattern bald_symbol_class RunForward SymbolClass
open LinkReference.Dynamic (VersionPattern)
open SymbolStarSplit SymbolUnescape SymbolPatternRead
namespace SymbolPatternExample
set_option linter.unusedSimpArgs false

/-- `a[b-d]*` -/
def pat : Slice Std.U8 := .from [97#u8,91#u8,98#u8,45#u8,100#u8,93#u8,42#u8] (by simp; scalar_tac)
/-- `acx` -/
def word : Slice Std.U8 := .from [97#u8,99#u8,120#u8] (by simp; scalar_tac)

theorem glob_ran : glob_match pat word = ok true := by
  unfold glob_match glob_match_loop0 pat word
  forward [glob_match_loop0.body,glob_match_loop0_loop0,glob_match_loop0_loop0.body,match_class,match_class_loop,match_class_loop.body,strip_two,class_member,class_byte,
    core.option.Option.and_then,get_ok,eq_ok,ne_ok]

theorem matched : LinkReference.Dynamic.VersionPattern.parse false false (nums pat.val) = .ok (said pat.val) ∧
    Relr.Dynamic.Script.Glob.accept (SymbolGlob.text (txt pat.val)) (txt word.val) = true :=
  ⟨parse_said (by simp [pat]) (by simp [pat]),(SymbolGlobLoop.glob_exact glob_ran).symm⟩

theorem valid : (Str.utf8 pat).IsValidUTF8 := (valid_iff pat).mpr ⟨"a[b-d]*".toList,by simp [pat]; decide⟩

theorem name_none : escaped_literal pat = ok none := by
  unfold escaped_literal escaped_literal_loop pat
  forward [escaped_literal_loop.body]

theorem literal : Pattern.is_literal false pat = ok false := by
  rw [literal_call]; simp [pat,SymbolStars.Plain]

theorem inner : ∀ l : Slice Std.U8, l.val = [97#u8,91#u8,98#u8,45#u8,100#u8,93#u8] →
    Pattern.parse_impl.closure.Insts.CoreOpsFunctionFnTupleShared1SliceU8Bool.call false () l = ok false := by
  intro l l_
  rw [plain_call,l_]; simp [SymbolStars.Plain]

theorem general_ran {t : String} (made : Str.Insts.AllocBorrowToOwnedString.to_owned pat = ok t) : general pat = ok (.Glob t) := by
  unfold general
  refine (first_ok (x := (⟨pat,0⟩ : core.slice.iter.Iter Std.U8)) rfl).trans ?_
  refine (first_ok (rest_call pat)).trans ?_
  have some_ : (pat.val.any fun x => decide (x = 63#u8 ∨ x = 91#u8 ∨ x = 92#u8)) = true := by simp [pat]
  simp only [uncurry,some_,ite_true]
  exact first_ok made

theorem parse_ran {t : String} (made : Str.Insts.AllocBorrowToOwnedString.to_owned pat = ok t) : Pattern.parse pat = ok (.Glob t) := by
  have general_ := general_ran made
  unfold Pattern.parse Pattern.parse_impl
  refine (first_ok (x := pat) rfl).trans ?_
  refine (first_ok literal).trans ?_
  refine (ite_eq_right (by simp)).trans ?_
  refine (ite_eq_right (by simp)).trans ?_
  refine (first_ok name_none).trans ?_
  refine (first_ok (one_eq pat 42#u8)).trans ?_
  refine (ite_eq_right (by simp [pat])).trans ?_
  obtain ⟨z,minus_,wrap_,z_⟩ := Straight.minusSize (Slice.len pat) 1#usize (by simp [pat])
  have z_ : z.val = 6 := by rw [z_]; simp [pat]
  have last_ : pat.index_usize z = ok 42#u8 := by simp [Slice.index_usize,z_,pat]
  have cut_ : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) pat {«end» := z} = ok (.from (pat.val.take 6) (by simp [pat]; scalar_tac)) := by
    simp [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeToUsizeSlice.index,z_,pat]
  have first_ : pat.index_usize 0#usize = ok 97#u8 := by simp [Slice.index_usize,pat]
  simp only [lift,minus_,wrap_,bind_ok,last_,cut_,first_,ite_true]
  refine (first_ok (inner _ (by rw [Slice.from_val]; rfl))).trans ?_
  refine (ite_eq_right (by simp)).trans ?_
  refine (ite_eq_right (by decide)).trans ?_
  simp only [Bool.false_eq_true,ite_false]
  exact general_

theorem parsed : ∃ t, alloc.string.String.as_bytes t = ok pat ∧ Pattern.parse pat = ok (.Glob t) ∧ Pattern.parse_owned t = ok (.Glob t) := by
  obtain ⟨t,made,back⟩ := Str.owned_borrow pat valid
  refine ⟨t,back,parse_ran made,?_⟩
  unfold Pattern.parse_owned Pattern.owned_is_exact
  refine (first_ok (x := pat) back).trans ?_
  refine (first_ok (x := false) literal).trans ?_
  refine (ite_eq_right (by simp)).trans ?_
  exact (first_ok (x := pat) back).trans (parse_ran made)

theorem kept : ∃ p, Pattern.parse pat = ok p ∧ Stands p (said pat.val) := by
  obtain ⟨t,_,ran,_⟩ := parsed
  obtain ⟨v,read,stands,_⟩ := pattern_exact (s := pat) (by simp [pat]) (by simp [pat]) ran
  have same := (parse_said (l := pat.val) (by simp [pat]) (by simp [pat])).symm.trans read
  exact ⟨_,ran,by rw [Except.ok.inj same]; exact stands⟩

theorem owned : ∃ t p, Pattern.parse_owned t = ok p ∧ Stands p (said pat.val) := by
  obtain ⟨t,back,_,ran⟩ := parsed
  exact ⟨t,_,ran,owned_stands back ran⟩

theorem quoted {σ : Type} [Foreign σ] : ∃ p, Pattern.exact_bytes (σ := σ) pat = ok p ∧ Stands p (.literal (nums pat.val)) := by
  have made : core.convert.IntoFrom.into text.Name.Insts.CoreConvertFromShared0Str (show Str from pat) = ok (.Owned pat) := by
    refine (first_ok (x := (.Owned pat : text.Text)) ?_).trans rfl
    refine (first_ok (x := pat) rfl).trans ?_
    exact (first_ok (x := pat) rfl).trans rfl
  have ran : Pattern.exact_bytes (σ := σ) pat = ok (.Exact (.Owned pat)) := by
    unfold Pattern.exact_bytes
    refine (first_ok (x := .Ok pat) ?_).trans (first_ok made)
    unfold core.str.converts.from_utf8
    rw [ite_eq_left (by simpa using valid)]
  exact ⟨_,ran,quoted_stands ran⟩

#print axioms matched
#print axioms kept
#print axioms owned
#print axioms quoted
end SymbolPatternExample
