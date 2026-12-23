import ElfReplaceImportsKept
import Straight

/-! The names that a placed object's kept sections use stay in its record, and count until the object changes. -/
open Aeneas Aeneas.Std Result ControlFlow
namespace bald_elf_replace_imports_kept
set_option linter.unusedSimpArgs false

abbrev Object := bald_elf_replace_state.Object
abbrev Use := String × alloc.vec.Vec (alloc.vec.Vec Std.U8) × Std.U32

/-- One new record of uses. Every object with the key takes it. -/
def noted (o : Object) (u : Use) : Object := if o.key = u.1 then { o with used := u.2.1, owner := u.2.2 } else o

private theorem copy_names (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
    alloc.vec.CloneVec.clone (core.clone.CloneallocvecVec core.clone.CloneU8) v = ok v := by
  have byte (b : alloc.vec.Vec Std.U8) : alloc.vec.CloneVec.clone core.clone.CloneU8 b = ok b := by
    obtain ⟨s,run,e⟩ := Straight.result (Slice.clone_spec (clone := core.clone.CloneU8.clone) (s := b.slice) (fun _ _ => rfl))
    simp only [alloc.vec.CloneVec.clone,run,← e,bind_ok,bind_tc_ok]
  obtain ⟨s,run,e⟩ := Straight.result (Slice.clone_spec (clone := (core.clone.CloneallocvecVec core.clone.CloneU8).clone) (s := v.slice)
    (fun b _ => byte b))
  simp only [alloc.vec.CloneVec.clone,run,← e,bind_ok,bind_tc_ok]

private theorem each (u : Use) (s : Slice Object) (rest : List Object) : ∀ (i : Nat)
    (back : core.slice.iter.IterMut Object → core.slice.iter.IterMut Object), s.val.drop i = rest →
    (∀ im : core.slice.iter.IterMut Object, im.slice.val.length = s.val.length →
      (back im).slice.val = (s.val.take i).map (noted · u) ++ im.slice.val.drop i) →
    ∃ im b, record_uses_loop0_loop0 ⟨s,i⟩ back u.1 u.2.1 u.2.2 = ok (im,b) ∧ (b im).slice.val = s.val.map (noted · u) := by
  have unroll (iter : core.slice.iter.IterMut Object) (back : core.slice.iter.IterMut Object → core.slice.iter.IterMut Object) :
      record_uses_loop0_loop0 iter back u.1 u.2.1 u.2.2 = (do
        let r ← record_uses_loop0_loop0.body u.1 u.2.1 u.2.2 iter back
        match r with
        | cont x => record_uses_loop0_loop0 x.1 x.2 u.1 u.2.1 u.2.2
        | done r => ok r) := by
    unfold record_uses_loop0_loop0
    rw [loop.eq_def]
    refine congrArg (record_uses_loop0_loop0.body u.1 u.2.1 u.2.2 iter back >>= ·) (funext fun r => ?_)
    cases r <;> rfl
  induction rest with
  | nil =>
    intro i back here held
    have le := List.drop_eq_nil_iff.mp here
    have over : ¬ i < s.len.val := by simp; omega
    rw [unroll]
    simp only [record_uses_loop0_loop0.body,core.slice.iter.IteratorIterMut.next,over,_root_.dite_false,uncurry,bind_ok,bind_tc_ok]
    refine ⟨_,_,rfl,?_⟩
    rw [held ⟨s,i⟩ rfl,List.take_of_length_le le,here,List.append_nil]
  | cons o rest ih =>
    intro i back here held
    have lt : i < s.val.length := by by_contra k; rw [List.drop_eq_nil_of_le (by omega)] at here; cases here
    have lt' : i < s.len.val := by simpa using lt
    rw [List.drop_eq_getElem_cons lt,List.cons.injEq] at here
    obtain ⟨e,tail⟩ := here
    subst e
    have look : (⟨s,i⟩ : core.slice.iter.IterMut Object).slice[i] = s.val[i] := rfl
    have front : (s.val.take (i + 1)).map (noted · u) = (s.val.take i).map (noted · u) ++ [noted s.val[i] u] := by
      rw [List.take_add_one,List.getElem?_eq_getElem lt,List.map_append]; rfl
    rw [unroll]
    simp only [record_uses_loop0_loop0.body,core.slice.iter.IteratorIterMut.next,lt',_root_.dite_true,look,uncurry,bind_ok,bind_tc_ok,
      alloc.string.String.Insts.CoreCmpPartialEqString.eq,copy_names]
    have go (x : Object) (is : x = noted s.val[i] u) : ∀ im : core.slice.iter.IterMut Object, im.slice.val.length = s.val.length →
        (back { im with slice := im.slice.setAtNat i x }).slice.val = (s.val.take (i + 1)).map (noted · u) ++ im.slice.val.drop (i + 1) := by
      intro im len
      subst is
      have set_ : (im.slice.setAtNat i (noted s.val[i] u)).val = im.slice.val.set i (noted s.val[i] u) := by simp only [Slice.setAtNat,Slice.from_val]
      rw [held _ (by simp only [set_,List.length_set]; exact len),front]
      simp only [set_]
      have at_ : i < (im.slice.val.set i (noted s.val[i] u)).length := by rw [List.length_set]; omega
      rw [List.drop_eq_getElem_cons at_,List.getElem_set_self,List.drop_set_of_lt (Nat.lt_succ_self i),List.append_assoc]; rfl
    by_cases same : s.val[i].key = u.1
    · simp only [same,decide_true,ite_true,bind_ok,bind_tc_ok]
      refine ih (i + 1) _ tail (go _ ?_)
      rw [noted,ite_eq_left same]; simp only [same]
    · simp only [same,decide_false,Bool.false_eq_true,ite_false,bind_ok,bind_tc_ok]
      refine ih (i + 1) _ tail (go _ ?_)
      rw [noted,ite_eq_right same]

/-- Every object ends with the last uses recorded for its key. -/
theorem recorded (objects : Slice Object) (uses : alloc.vec.Vec Use) :
    ∃ s, record_uses objects uses = ok s ∧ s.val = objects.val.map fun o => uses.val.foldl noted o := by
  have unroll (iter : alloc.vec.into_iter.IntoIter Use) (s : Slice Object) : record_uses_loop0 iter s = (do
      let r ← record_uses_loop0.body iter s
      match r with
      | cont x => record_uses_loop0 x.1 x.2
      | done r => ok r) := by
    unfold record_uses_loop0
    rw [loop.eq_def]
    refine congrArg (record_uses_loop0.body iter s >>= ·) (funext fun r => ?_)
    cases r <;> rfl
  have all (rest : List Use) : ∀ (iter : alloc.vec.into_iter.IntoIter Use) (s : Slice Object), iter.val = rest →
      ∃ r, record_uses_loop0 iter s = ok r ∧ r.val = s.val.map fun o => rest.foldl noted o := by
    induction rest with
    | nil =>
      intro iter s here
      have go : alloc.vec.into_iter.IteratorIntoIter.next iter = ok (none,iter) := by
        unfold alloc.vec.into_iter.IteratorIntoIter.next; split
        · rfl
        · rename_i h; rw [here] at h; cases h
      rw [unroll]
      simp only [record_uses_loop0.body,go,uncurry,bind_ok,bind_tc_ok]
      exact ⟨_,rfl,by simp⟩
    | cons u rest ih =>
      intro iter s here
      obtain ⟨tail,go,left⟩ : ∃ t, alloc.vec.into_iter.IteratorIntoIter.next iter = ok (some u,t) ∧ t.val = rest := by
        unfold alloc.vec.into_iter.IteratorIntoIter.next; split
        · rename_i h; rw [here] at h; cases h
        · rename_i h; rw [here] at h; cases h
          exact ⟨_,rfl,by simp⟩
      obtain ⟨im,b,run,val⟩ := each u s _ 0 (fun im => im) rfl (by simp)
      have start : core.slice.Slice.iter_mut s = ok (⟨s,0⟩,fun it => it.slice) := rfl
      obtain ⟨r,more,rv⟩ := ih tail (b im).slice left
      rw [unroll]
      simp only [record_uses_loop0.body,go,start,run,uncurry,bind_ok,bind_tc_ok]
      exact ⟨r,more,by rw [rv,val,List.map_map]; rfl⟩
  have start : alloc.vec.IntoIteratorVec.into_iter uses = ok uses := rfl
  obtain ⟨s,run,val⟩ := all _ uses objects rfl
  exact ⟨s,(Straight.pass start _).trans run,val⟩

variable {T C R N : Type}

/-- The objects laid out again, apart from those that change now, give their uses in order. -/
theorem retained (changedFn : core.ops.function.Fn T Str Bool) (c : T) (changed : String → Bool) (objects : Slice Object)
    (tells : ∀ k, (do let s ← alloc.string.String.Insts.CoreOpsDerefDerefStr.deref k; changedFn.call c s) = ok (changed k)) :
    ∃ v, retained_uses changedFn objects c = ok v ∧
      v.val.map (·.val) = (objects.val.filter fun o => o.present.isNone && !changed o.key).map (·.used.val) := by
  have mx := objects.property
  have unroll (iter : core.slice.iter.Iter Object) (v : alloc.vec.Vec (Slice (alloc.vec.Vec Std.U8))) :
      retained_uses_loop changedFn iter c v = (do
        let r ← retained_uses_loop.body changedFn c iter v
        match r with
        | cont x => retained_uses_loop changedFn x.1 c x.2
        | done r => ok r) := by
    unfold retained_uses_loop
    rw [loop.eq_def]
    refine congrArg (retained_uses_loop.body changedFn c iter v >>= ·) (funext fun r => ?_)
    cases r <;> rfl
  have all (rest : List Object) : ∀ (i : Nat) (v : alloc.vec.Vec (Slice (alloc.vec.Vec Std.U8))), objects.val.drop i = rest → v.val.length ≤ i →
      ∃ r, retained_uses_loop changedFn ⟨objects,i⟩ c v = ok r ∧
        r.val.map (·.val) = v.val.map (·.val) ++ (rest.filter fun o => o.present.isNone && !changed o.key).map (·.used.val) := by
    induction rest with
    | nil =>
      intro i v here _
      have go : core.slice.iter.IteratorSliceIter.next ⟨objects,i⟩ = ok (none,⟨objects,i⟩) := by
        simp [core.slice.iter.IteratorSliceIter.next,Nat.not_lt.mpr (List.drop_eq_nil_iff.mp here)]
      rw [unroll]
      simp only [retained_uses_loop.body,go,uncurry,bind_ok,bind_tc_ok]
      exact ⟨_,rfl,by simp⟩
    | cons o rest ih =>
      intro i v here room
      have lt : i < objects.val.length := by by_contra k; rw [List.drop_eq_nil_of_le (by omega)] at here; cases here
      rw [List.drop_eq_getElem_cons lt,List.cons.injEq] at here
      have go : core.slice.iter.IteratorSliceIter.next ⟨objects,i⟩ = ok (some o,⟨objects,i + 1⟩) := by
        simp [core.slice.iter.IteratorSliceIter.next,lt]
        exact here.1
      rw [unroll]
      simp only [retained_uses_loop.body,go,uncurry,bind_ok,bind_tc_ok]
      cases kept : o.present with
      | some _ =>
        simp only [core.option.Option.is_none,Option.isNone_some,Bool.false_eq_true,ite_false,bind_ok,bind_tc_ok]
        obtain ⟨r,run,val⟩ := ih (i + 1) v here.2 (by omega)
        exact ⟨r,run,by rw [val]; simp [kept]⟩
      | none =>
        obtain ⟨s,key,ask⟩ : ∃ s, alloc.string.String.Insts.CoreOpsDerefDerefStr.deref o.key = ok s ∧ changedFn.call c s = ok (changed o.key) := by
          have := tells o.key
          cases run : alloc.string.String.Insts.CoreOpsDerefDerefStr.deref o.key with
          | ret s => rw [run] at this; exact ⟨s,rfl,by simpa using this⟩
          | vis e k => rw [run] at this; simp at this
          | div => rw [run] at this; simp at this
        simp only [core.option.Option.is_none,Option.isNone_none,ite_true,key,ask,bind_ok,bind_tc_ok]
        cases now : changed o.key with
        | true =>
          simp only [ite_true,bind_ok,bind_tc_ok]
          obtain ⟨r,run,val⟩ := ih (i + 1) v here.2 (by omega)
          exact ⟨r,run,by rw [val]; simp [now]⟩
        | false =>
          have whole : ∃ w, alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice (alloc.vec.Vec Std.U8)) o.used () = ok w ∧
              w.val = o.used.val := ⟨o.used.slice,by simp [alloc.vec.Vec.index],rfl⟩
          obtain ⟨w,cut,same⟩ := whole
          obtain ⟨v',push,added⟩ := Straight.result (alloc.vec.Vec.push_spec v w (by omega))
          simp only [Bool.false_eq_true,ite_false,cut,push,bind_ok,bind_tc_ok]
          obtain ⟨r,run,val⟩ := ih (i + 1) v' here.2 (by rw [added]; simp; omega)
          exact ⟨r,run,by rw [val,added]; simp [kept,now,same]⟩
  have start : SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter objects = ok ⟨objects,0⟩ := rfl
  obtain ⟨r,run,val⟩ := all _ 0 (alloc.vec.Vec.new _) rfl (by simp)
  exact ⟨r,(Straight.pass start _).trans run,by rw [val]; simp⟩

/-- A name counts if a current section or a retained object uses it. Another object that names it is a reason to look. -/
theorem holds_exact (currentFn : core.ops.function.Fn C (Slice Std.U8) Bool) (retainedFn : core.ops.function.Fn R (Slice Std.U8) Bool)
    (namedFn : core.ops.function.FnOnce N Unit Bool) (u : Uses C R) (term : Slice Std.U8) (n : N) (a b d : Bool)
    (now : currentFn.call u.current term = ok a) (before : retainedFn.call u.retained term = ok b) (named : namedFn.call_once n () = ok d) :
    Uses.holds currentFn retainedFn u term = ok (a || b) ∧ Uses.wanted currentFn retainedFn namedFn u term n = ok (a || b || d) := by
  have both : Uses.holds currentFn retainedFn u term = ok (a || b) := by
    simp only [Uses.holds,now,before,bind_ok,bind_tc_ok]; cases a <;> simp
  refine ⟨both,?_⟩
  simp only [Uses.wanted,both,named,bind_ok,bind_tc_ok]
  cases a <;> cases b <;> simp

#print axioms recorded
#print axioms retained
#print axioms holds_exact
end bald_elf_replace_imports_kept
