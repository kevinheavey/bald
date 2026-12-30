import MachoInputNumbers
import MachoInputSections
import MachoLinkBaldRest

/-! The arguments that an object adds to the command. -/
open Aeneas Aeneas.Std Result LinkBytes ParseRun ControlFlow bald_macho_atoms
open Stub (field)
open MachoLink.Bald (Worded)
open bald_macho_atoms.bald_macho_read
namespace MachoInput
variable {σ : Type} [Foreign σ] [Calls σ]
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

theorem upto_length (l : List Std.U8) : (upto l).length = l.findIdx (fun x => decide (x = 0#u8)) := by
  unfold upto
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.takeWhile_cons,List.findIdx_cons]
    by_cases h : b = 0#u8 <;> simp [h]
    simpa using ih

/-- A word from `p` on, which a zero ends. -/
theorem word_ok {l : List Std.U8} {p : Nat} {w} (h : MachoLink.Read.name (bytes l) p (bytes l).size = .ok w) (le : p ≤ l.length) :
    w = CoreLink.spell (bytes (upto (l.drop p))) ∧ CoreLink.findZero (bytes l) p (bytes l).size = p + (upto (l.drop p)).length := by
  have size : (bytes l).size = p + (l.length-p) := by simp; omega
  have all : field l p (l.length-p) = l.drop p := by simp [field]
  unfold MachoLink.Read.name at h
  obtain ⟨_,_,h⟩ := CoreLink.bind_ok.mp h
  cases h
  rw [Nat.min_self,size,cut_name l p _ (by omega),zero_found l _ _ (by omega),all]
  exact ⟨rfl,rfl⟩

theorem owned_ok {s : Str} {t : String} (valid : (Str.utf8 s).validateUTF8 = true) (h : Str.Insts.AllocBorrowToOwnedString.to_owned s = ok t) : CoreLink.named t = CoreLink.spell (bytes (Slice.val s)) := by
  have spec := Str.Insts.AllocBorrowToOwnedString.to_owned.spec s (ByteArray.validateUTF8_eq_true_iff.mp valid)
  rw [h] at spec
  simp only [WP.spec_ok] at spec
  unfold CoreLink.named
  rw [show t.toUTF8 = _ from spec]
  congr 1
  apply ByteArray.ext
  unfold Str.utf8 bytes raw
  simp only [List.data_toByteArray]
  congr 1
  apply List.map_congr_left
  intro b _
  apply UInt8.toNat_inj.mp
  show b.val % 256 = b.bv.toNat
  exact Nat.mod_eq_of_lt b.bv.isLt

theorem option_ok (pods : Pods σ) {nm : Str} {command : Slice Std.U8} {args} (h : linker_option (σ := σ) nm command = ok (.Ok args)) :
    ∀ words, Worded (bytes command.val) (num command.val 8 4) 12 words → args.val.map CoreLink.named = words := by
  intro words lean
  unfold linker_option at h
  peel h with r read
  pass h with count e
  subst e
  obtain ⟨_,count_⟩ := read_ok pods.word read
  rw [num_part _ _ _ _ _ (by decide)] at count_
  peel h with last e1
  have last_ : last.val = num command.val 8 4 := by rw [← same e1,widened]; simpa using count_
  skip h with few
  peel h with o e2
  peel h with rest e3
  have rest_ : rest.val = command.val.drop 12 := by
    simp only [core.slice.Slice.get,core.slice.index.SliceIndexRangeFromUsizeSlice.get] at e2
    rcases tested e2 with ⟨_,e2⟩ | ⟨no,e2⟩
    · cases same e2
      cases same e3
      simp
    · cases same e2
      have no : ¬12 ≤ command.val.length := by simpa [Slice.length] using no
      unfold core.option.Option.unwrap_or_default at e3
      try dsimp only at e3
      unfold Shared0Slice.Insts.CoreDefaultDefault.default at e3
      rw [List.drop_eq_nil_of_le (by omega),← same e3]
      exact List.eq_nil_of_length_eq_zero rfl
  peel h with i e4
  two h with args1 o1 all
  rw [← last_] at lean
  suffices ends : (o1 = none → args1.val.map CoreLink.named = words) ∧ ∀ a, o1 ≠ some (.Ok a) by
    cases o1 with
    | none => cases same h; exact ends.1 rfl
    | some r1 => exact absurd (congrArg some (same h)) (ends.2 _)
  unfold linker_option_loop at all
  refine loop_ok (Inv := fun x => x.1.end = last ∧ ∃ p more, x.2.1.val = command.val.drop p ∧ Worded (bytes command.val) (last.val-x.1.start.val) p more ∧ x.2.2.val.map CoreLink.named ++ more = words)
    (left := fun x => x.1.end.val-x.1.start.val) (Post := fun x => (x.2 = none → x.1.val.map CoreLink.named = words) ∧ ∀ a, x.2 ≠ some (.Ok a)) ?_ ?_ _ _ ⟨rfl,12,words,rest_,by simpa using lean,by simp [alloc.vec.Vec.with_capacity,alloc.vec.Vec.new]⟩ all
  · rintro ⟨it,rest,args⟩ ⟨it',rest',args'⟩ ⟨end_,p,more,here,lean,total⟩ run
    dsimp only at end_ here lean total ⊢
    unfold linker_option_loop.body at run
    two run with o it1 step
    rcases ParseRun.range_ok step with ⟨rfl,_⟩ | ⟨rfl,lt,e1,s1⟩
    · cases same run
    try dsimp only at run e1 s1 lt
    peel run with b e2
    have b_ : b = decide (rest.val = []) := by
      rw [← same e2]
      simp [Slice.length]
    rcases tested run with ⟨yes,run⟩ | ⟨no,run⟩
    · exfalso
      peel run with a e3
      peel run with a1 e4
      peel run with er e5
      cases same run
    have some_ : p < command.val.length := by
      by_contra ge
      rw [here,List.drop_eq_nil_of_le (by omega)] at b_
      exact no (by rw [b_]; rfl)
    peel run with i e3
    cases same e3
    two run with found u e4
    rw [core.slice.iter.IteratorSliceIter.position_eq _ () (fun x => decide (x = 0#u8)) (fun _ => rfl)] at e4
    peel run with r1 e5
    peel run with cf tried
    rcases branched.mp tried with ⟨n,rfl,rfl⟩ | ⟨e,rfl,rfl⟩
    rotate_left
    · exfalso; peel run with r2 back; cases same run
    have found_ : found = some n := by
      unfold core.option.Option.Insts.AnyhowContextTNever.with_context at e5
      cases found with
      | none => cases same e5
      | some x => cases same e5; rfl
    subst found_
    have n_ : n.val = (upto rest.val).length ∧ n.val < rest.val.length := by
      rw [upto_length]
      split at e4
      · rename_i lt'
        cases same e4
        exact ⟨UScalar.ofNatCore_val_eq _,lt_of_eq_of_lt (UScalar.ofNatCore_val_eq _) lt'⟩
      · cases same e4
    try dsimp only at run
    peel run with s cut
    have s_ : s.val = upto rest.val := by
      rw [← upto_prefix,← n_.1]
      simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeToUsizeSlice.index] at cut
      split at cut
      · cases same cut; simp [List.slice]
      · exact (failed cut).elim
    peel run with r2 e6
    peel run with r3 e7
    peel run with cf1 tried1
    rcases branched.mp tried1 with ⟨t,rfl,rfl⟩ | ⟨e,rfl,rfl⟩
    rotate_left
    · exfalso; peel run with r2 back; cases same run
    obtain ⟨valid,t_⟩ : (Str.utf8 s).validateUTF8 = true ∧ t = s := by
      unfold core.result.Result.Insts.AnyhowContext.with_context at e7
      unfold core.str.converts.from_utf8 at e6
      have e6 := same e6
      subst e6
      split at e7
      · rename_i heq
        cases same e7
        split at heq
        · cases heq; exact ⟨by assumption,rfl⟩
        · cases heq
      · cases same e7
    subst t_
    try dsimp only at run
    peel run with w e8
    peel run with args1 push
    peel run with n1 e9
    have n1_ : n1.val = n.val + 1 := by
      have : n1.val = n.val + (1#usize).val := by
        first
          | exact plus e9
          | exact wrapped (m := Slice.len rest) e9 (by show _ + 1 ≤ rest.val.length; omega)
      exact this
    peel run with rest1 cut1
    have rest1_ : rest1.val = rest.val.drop n1.val := by
      simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeFromUsizeSlice.index] at cut1
      split at cut1
      · cases same cut1; simp
      · exact (failed cut1).elim
    cases same run
    have lt : it.start.val < last.val := by rw [← end_]; exact lt
    obtain ⟨m,m_⟩ : ∃ m, last.val-it.start.val = m+1 := ⟨last.val-it.start.val-1,by omega⟩
    rw [m_] at lean
    cases lean with
    | @cons _ _ w' l one more =>
    obtain ⟨w_,z_⟩ := word_ok one (by omega)
    rw [z_] at more
    refine ⟨⟨e1.trans end_,_,l,?_,by rw [show last.val-it'.start.val = m by omega]; exact more,?_⟩,by rw [e1,s1]; have := end_; omega⟩
    · rw [rest1_,here,List.drop_drop,← here,n1_,n_.1]; congr 1
    · rw [← total,pushed push,List.map_append,List.append_assoc]
      congr 1
      show CoreLink.named w :: l = _
      rw [owned_ok valid e8,s_,w_,here]
  · rintro ⟨it,rest,args⟩ ⟨args',o'⟩ ⟨end_,p,more,here,lean,total⟩ run
    dsimp only at end_ here lean total ⊢
    unfold linker_option_loop.body at run
    two run with o it1 step
    rcases ParseRun.range_ok step with ⟨rfl,past⟩ | ⟨rfl,lt,e1,s1⟩
    · cases same run
      rw [show last.val-it.start.val = 0 by rw [← end_]; omega] at lean
      cases lean
      rw [List.append_nil] at total
      exact ⟨fun _ => total,fun _ e => (by cases e)⟩
    try dsimp only at run
    peel run with b e2
    rcases tested run with ⟨yes,run⟩ | ⟨no,run⟩
    · peel run with a e3
      peel run with a1 e4
      peel run with er e5
      cases same run
      exact ⟨fun e => (by cases e),fun _ e => (by cases e)⟩
    peel run with i e3
    two run with found u e4
    peel run with r1 e5
    peel run with cf tried
    rcases branched.mp tried with ⟨n,rfl,rfl⟩ | ⟨e,rfl,rfl⟩
    rotate_left
    · peel run with r2 back; cases same run
      exact ⟨fun e => (by cases e),fun _ e => (by cases e; exact residual back)⟩
    try dsimp only at run
    peel run with s cut
    peel run with r2 e6
    peel run with r3 e7
    peel run with cf1 tried1
    rcases branched.mp tried1 with ⟨t,rfl,rfl⟩ | ⟨e,rfl,rfl⟩
    rotate_left
    · peel run with r2 back; cases same run
      exact ⟨fun e => (by cases e),fun _ e => (by cases e; exact residual back)⟩
    try dsimp only at run
    peel run with w e8
    peel run with args1 push
    peel run with n1 e9
    peel run with rest1 cut1
    cases same run

#print axioms option_ok
end MachoInput
