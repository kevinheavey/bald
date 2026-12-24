import MachoDriverLd64
import Straight

/-! Which conflict between Mach-O options a link reports, and the runtime search paths of an image. -/
open Aeneas Aeneas.Std Result
namespace bald_macho_driver_ld64
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ]

/-- Two treatments of undefined symbols need a flat namespace. -/
def needsFlat : bald_args_macho.UndefinedTreatment → Option Str
  | .Error | .DynamicLookup => none
  | .Suppress => some (toStr "'-undefined suppress' only valid with '-flat_namespace'")
  | .Warning => some (toStr "'-undefined warning' only valid with '-flat_namespace'")

/-- The first conflict: the treatment of undefined symbols, then two lists of exports. An empty unexported list names nothing and conflicts with nothing. -/
def conflict (args : bald_args_macho.MachoArgs) : Option Str :=
  if !args.flat_namespace && (needsFlat args.undefined).isSome then needsFlat args.undefined
  else if args.exported_symbols.isSome && args.unexported_symbols.any fun names => !names.val.isEmpty then
    some (toStr "cannot use both exported and unexported symbol lists")
  else none

theorem treatment_exact (args : bald_args_macho.MachoArgs) :
    bald_args_macho.MachoArgs.undefined_treatment_error args =
      ok (if args.flat_namespace then none else needsFlat args.undefined) := by
  unfold bald_args_macho.MachoArgs.undefined_treatment_error
  cases args.flat_namespace
  · cases args.undefined <;> simp [bald_args_macho.UndefinedTreatment.flat_only,needsFlat]
  · simp

theorem lists_exact (names : Option (alloc.vec.Vec bald_symbol_pattern.bytes.BytePattern)) :
    (do let o ← core.option.Option.as_ref names
        core.option.Option.is_some_and namespace_error.closure.Insts.CoreOpsFunctionFnOnceTupleShared1VecBytePatternBool o ()) =
      ok (names.any fun names => !names.val.isEmpty) := by
  cases names with
  | none => simp [core.option.Option.as_ref,core.option.Option.is_some_and]
  | some names =>
    simp [core.option.Option.as_ref,core.option.Option.is_some_and,
      namespace_error.closure.Insts.CoreOpsFunctionFnOnceTupleShared1VecBytePatternBool.call_once,alloc.vec.Vec.is_empty]
    cases names.val <;> simp

theorem namespace_exact (args : bald_args_macho.MachoArgs) :
    namespace_error args = ok (conflict args) := by
  unfold namespace_error conflict
  rw [treatment_exact]
  simp only [bind_ok,bind_tc_ok]
  have lists := lists_exact args.unexported_symbols
  generalize args.unexported_symbols.any (fun names => !names.val.isEmpty) = named at lists ⊢
  cases needsFlat args.undefined <;> cases args.flat_namespace <;>
    cases args.exported_symbols <;> cases named <;>
    simp [core.option.Option.is_some] <;> simp [← bind_tc_eq] at lists <;> simp_all

def bytes : alloc.borrow.Cow (Slice Std.U8) (alloc.vec.Vec Std.U8) → List Std.U8
  | .Borrowed s => s.val
  | .Owned v => v.val

theorem same_exact (path : rpaths.closure) (seen : alloc.vec.Vec Std.U8) :
    rpaths.closure.Insts.CoreOpsFunctionFnMutTupleShared1VecU8Bool.call_mut path seen =
      ok (decide (seen.val = bytes path),path) := by
  have inj (a b : List Std.U8) : (a.map UScalar.val == b.map UScalar.val) = decide (a = b) := by
    apply Bool.eq_iff_iff.mpr
    simp [(List.map_injective_iff.mpr (fun _ _ h => UScalar.eq_of_val_eq h)).eq_iff]
  unfold rpaths.closure.Insts.CoreOpsFunctionFnMutTupleShared1VecU8Bool.call_mut
  cases path <;>
    simp [alloc.vec.Vec.as_slice,alloc.borrow.Cow.Insts.CoreConvertAsRef.as_ref,core.slice.cmp.PartialEqSlice.eq_u8,inj,bytes,
      Slice.Insts.AllocBorrowToOwnedVec,alloc.vec.Vec.Insts.CoreBorrowBorrowSlice,
      alloc.vec.Vec.Insts.CoreBorrowBorrowSlice.borrow,alloc.vec.Vec.deref] <;> congr

theorem owned_exact (path : alloc.borrow.Cow (Slice Std.U8) (alloc.vec.Vec Std.U8)) :
    ∃ v, alloc.borrow.Cow.into_owned (Slice.Insts.AllocBorrowToOwnedVec core.clone.CloneU8) path = ok v ∧ v.val = bytes path := by
  cases path with
  | Owned v => exact ⟨v,by simp [alloc.borrow.Cow.into_owned],rfl⟩
  | Borrowed s =>
    obtain ⟨v,run,is⟩ := Straight.result (alloc.slice.Slice.to_vec_spec core.clone.CloneU8 s (by simp))
    refine ⟨v,?_,by rw [is]; rfl⟩
    simpa [alloc.borrow.Cow.into_owned,Slice.Insts.AllocBorrowToOwnedVec,Slice.Insts.AllocBorrowToOwnedVec.to_owned] using run

/-- Each path keeps its native bytes, and only the first of several equal ones stays, in order. The other list has the
repeats: the two lists together are the paths of the command. This holds for any decoder that reads each name. -/
theorem rpaths_exact (names : Slice String) (native : String → List Std.U8)
    (decodes : ∀ word ∈ names.val, ∃ text path, alloc.string.String.Insts.CoreOpsDerefDerefStr.deref word = ok text ∧
      bald_input_file_name.decode text = ok path ∧ bytes path = native word) :
    ∃ paths, rpaths names = ok paths ∧ paths.1.val.map (·.val) = (names.val.map native).eraseDups ∧
      (paths.1.val.map (·.val) ++ paths.2.val.map (·.val)).Perm (names.val.map native) := by
  refine Straight.result ?_
  unfold rpaths rpaths_loop
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok,bind_tc_ok]
  refine loop.spec_decr_nat (measure := fun x => names.val.length-x.1.i)
    (inv := fun x => x.1.slice = names ∧ x.1.i ≤ names.val.length ∧ x.2.1.val.length ≤ x.1.i ∧ x.2.2.val.length ≤ x.1.i ∧
      x.2.1.val.map (·.val) ++ (((names.val.drop x.1.i).map native).filter (· ∉ x.2.1.val.map (·.val))).eraseDups =
        (names.val.map native).eraseDups ∧
      (x.2.1.val.map (·.val) ++ x.2.2.val.map (·.val)).Perm ((names.val.take x.1.i).map native))
    _ _ _ ?_ (by simp [alloc.vec.Vec.with_capacity])
  rintro ⟨⟨s,i⟩,seen,twice⟩ ⟨same,high,few,few',are,all⟩
  simp only at same high few few' are all
  subst same
  dsimp only
  unfold rpaths_loop.body
  by_cases more : i < s.val.length
  · have next : core.slice.iter.IteratorSliceIter.next ⟨s,i⟩ = ok (some s.val[i],⟨s,i+1⟩) := by
      simp [core.slice.iter.IteratorSliceIter.next,more]
      rfl
    obtain ⟨text,path,text_,read,is⟩ := decodes s.val[i] (List.getElem_mem more)
    have any := core.slice.iter.IteratorSliceIter.any_eq rpaths.closure.Insts.CoreOpsFunctionFnMutTupleShared1VecU8Bool path
      (fun v => decide (v.val = bytes path)) (same_exact path) seen.deref 0
    obtain ⟨own,owned,same⟩ := owned_exact path
    have room := s.property
    simp only [next,bind_ok,bind_tc_ok,uncurry_apply_pair,text_,read,core.slice.Slice.iter,any,List.drop_zero]
    have taken : (s.val.take (i+1)).map native = (s.val.take i).map native ++ [bytes path] := by
      rw [List.take_succ_eq_append_getElem more,List.map_append,List.map_singleton,is]
    rw [List.drop_eq_getElem_cons more,List.map_cons,← is] at are
    have mem : (seen.deref.val.any fun v => decide (v.val = bytes path)) = decide (bytes path ∈ seen.val.map (·.val)) := by
      rw [show seen.deref.val = seen.val by simp [alloc.vec.Vec.deref]]
      induction seen.val with
      | nil => rfl
      | cons v vs ih => simp only [List.any_cons,ih,List.map_cons,List.mem_cons,Bool.decide_or,eq_comm (a := bytes path)]
    rw [mem]
    by_cases repeated : bytes path ∈ seen.val.map (·.val)
    · have quiet : (List.filter (· ∉ seen.val.map (·.val)) ((s.val.drop (i+1)).map native)) =
          List.filter (· ∉ seen.val.map (·.val)) (bytes path :: (s.val.drop (i+1)).map native) := by
        rw [List.filter_cons_of_neg (by simpa using repeated)]
      rw [← quiet] at are
      obtain ⟨twice',push,isPush⟩ := Straight.result (alloc.vec.Vec.push_spec twice own (by omega))
      simp only [repeated,decide_true,ite_true,owned,uncurry_apply_pair,push,bind_ok,bind_tc_ok,WP.spec_ok]
      refine ⟨⟨trivial,by omega,by omega,by rw [isPush]; simp; omega,are,?_⟩,by omega⟩
      rw [taken,isPush,List.map_append,List.map_singleton,same,← List.append_assoc]
      exact all.append_right _
    · obtain ⟨seen',push,isPush⟩ := Straight.result (alloc.vec.Vec.push_spec seen own (by omega))
      simp only [repeated,decide_false,Bool.false_eq_true,ite_false,owned,uncurry_apply_pair,push,bind_ok,bind_tc_ok,WP.spec_ok]
      refine ⟨⟨trivial,by omega,by rw [isPush]; simp; omega,by omega,?_,?_⟩,by omega⟩
      · rw [← are,List.filter_cons_of_pos (by simpa using repeated),List.eraseDups_cons,isPush,List.filter_filter]
        simp only [List.map_append,List.map_cons,List.map_nil,same,List.append_assoc,List.singleton_append]
        congr 4
        funext x
        by_cases a : x = bytes path <;> by_cases b : x ∈ seen.val.map (·.val) <;> simp [a,b]
      · rw [taken,isPush,List.map_append,List.map_singleton,same,List.append_assoc]
        exact (List.perm_append_comm.append_left _).trans (by rw [← List.append_assoc]; exact all.append_right _)
  · have next : core.slice.iter.IteratorSliceIter.next ⟨s,i⟩ = ok (none,⟨s,i⟩) := by
      simp [core.slice.iter.IteratorSliceIter.next,more]
    simp only [next,bind_ok,bind_tc_ok,uncurry_apply_pair,WP.spec_ok]
    rw [List.take_of_length_le (by omega)] at all
    refine ⟨?_,all⟩
    rw [← are,List.drop_of_length_le (by omega)]
    simp

#print axioms namespace_exact
#print axioms rpaths_exact
end bald_macho_driver_ld64
