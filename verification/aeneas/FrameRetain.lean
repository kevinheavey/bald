import EhFrameCollect
import LoopRounds
import Straight

/-! GNU mode drops the CIEs that no FDE uses. `retain_live_cies` compacts the records and the keys of the CIEs, given
the new number of each CIE. -/
open Aeneas Aeneas.Std Result ControlFlow bald_eh_frame_collect
namespace FrameRetain
variable {K : Type}

/-- The entries of `xs` that stay, where the first one has the number `a` and `numbers` has `DEAD` for each one that goes. -/
def survivors {α : Type} (numbers : List Std.U32) (a : Nat) : List α → List α
  | [] => []
  | x :: xs => if numbers[a]? = some bald_eh_frame_runs.cies.DEAD then survivors numbers (a+1) xs else x :: survivors numbers (a+1) xs

theorem survivors_le {α : Type} (numbers : List Std.U32) : ∀ (xs : List α) a, (survivors numbers a xs).length ≤ xs.length
  | [], _ => Nat.le_refl _
  | _ :: xs, a => by
    have := survivors_le numbers xs (a+1)
    unfold survivors
    split <;> simp only [List.length_cons] <;> omega

/-- The CIE that a record is, or that owns it, has a new number. -/
def stays (numbers : List Std.U32) (r : Rec) : Bool := numbers[r.payload.val]? ≠ some bald_eh_frame_runs.cies.DEAD

def moved (numbers : List Std.U32) (r : Rec) : Rec := {r with payload := (numbers[r.payload.val]?).getD r.payload}

private theorem get (v : alloc.vec.Vec Std.U32) (i : Std.Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v i = ok v.val[i.val] := by
  simp [alloc.vec.Vec.index_slice_index,alloc.vec.Vec.index_usize,h]

private theorem wide (x : Std.U32) : (UScalar.cast .Usize x : Std.Usize).val = x.val := by
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt (by scalar_tac)

private theorem retain_cons {T F : Type} (pred : core.ops.function.FnMut F T Bool) {f next : F} {x : T} {xs ys : List T}
    {keep : Bool} (one : pred.call_mut f x = ok (keep,next)) (rest : alloc.vec.retainList pred next xs = ok ys) :
    alloc.vec.retainList pred f (x :: xs) = ok (if keep then x :: ys else ys) := by
  rw [alloc.vec.retainList,one]
  simp only [bind_ok,uncurry_apply_pair,rest]

/-- The records that stay. -/
theorem kept (numbers : alloc.vec.Vec Std.U32) : ∀ rs : List Rec, (∀ r ∈ rs, r.payload.val < numbers.val.length) →
    alloc.vec.retainList (retain_live_cies.closure.Insts.CoreOpsFunctionFnMutTupleShared3RecBool K) numbers rs =
      ok (rs.filter (stays numbers.val))
  | [], _ => rfl
  | r :: rs, inside => by
    have lt := inside r List.mem_cons_self
    have call : core.ops.function.FnMut.call_mut (retain_live_cies.closure.Insts.CoreOpsFunctionFnMutTupleShared3RecBool K) numbers r =
        ok (stays numbers.val r,numbers) := by
      have one := get numbers (UScalar.cast .Usize r.payload) (by rw [wide]; exact lt)
      simp only [wide] at one
      simp only [retain_live_cies.closure.Insts.CoreOpsFunctionFnMutTupleShared3RecBool.call_mut,lift,bind_ok,one,stays,
        List.getElem?_eq_getElem lt]
      by_cases h : numbers.val[r.payload.val] = bald_eh_frame_runs.cies.DEAD <;> simp [h]
    refine (retain_cons _ call (kept numbers rs fun x m => inside x (List.mem_cons_of_mem _ m))).trans ?_
    cases h : stays numbers.val r <;> simp [h]

/-- The keys that stay. The closure counts them. -/
theorem keys_kept (numbers : alloc.vec.Vec Std.U32) : ∀ (ks : List K) (i : Std.Usize), i.val + ks.length = numbers.val.length →
    alloc.vec.retainList (retain_live_cies.closure_1.Insts.CoreOpsFunctionFnMutTupleShared4KBool K) (numbers,i) ks =
      ok (survivors numbers.val i.val ks)
  | [], _, _ => rfl
  | k :: ks, i, all => by
    simp only [List.length_cons] at all
    have lt : i.val < numbers.val.length := by omega
    have top := numbers.property
    obtain ⟨j,add,wrap,is⟩ := Straight.plusSize i 1#usize (by change _+1 ≤ _; omega)
    change j.val = i.val+1 at is
    have call : core.ops.function.FnMut.call_mut (retain_live_cies.closure_1.Insts.CoreOpsFunctionFnMutTupleShared4KBool K) (numbers,i) k =
        ok (numbers.val[i.val] != bald_eh_frame_runs.cies.DEAD,(numbers,j)) := by
      have pure_ {α : Type} (x : α) : lift x = ok x := rfl
      have both := And.intro (And.intro add wrap) @pure_
      simp only [core.ops.function.FnMut.dropBack,
        retain_live_cies.closure_1.Insts.CoreOpsFunctionFnMutTupleShared4KBool.call_mut,get numbers i lt,bind_ok,both,uncurry]
      exact bind_ok _ _
    refine (retain_cons _ call (keys_kept numbers ks j (by omega))).trans ?_
    rw [survivors,List.getElem?_eq_getElem lt,is]
    by_cases h : numbers.val[i.val] = bald_eh_frame_runs.cies.DEAD <;> simp [h]

private theorem over (s : Slice Rec) (i : Nat) (h : s.val.length ≤ i) :
    core.slice.iter.IteratorIterMut.next ⟨s,i⟩ = ok (none,⟨s,i⟩,fun it _ => it) := by
  have past : ¬ i < s.val.length := by omega
  simp [core.slice.iter.IteratorIterMut.next,past]

private theorem next (s : Slice Rec) (i : Nat) (h : i < s.val.length) : ∃ back,
    core.slice.iter.IteratorIterMut.next ⟨s,i⟩ = ok (some s.val[i],⟨s,i+1⟩,back) ∧
      (∀ it x, back it (some x) = ⟨it.slice.setAtNat i x,it.i⟩) := by
  refine ⟨fun it x => match x with | none => it | some x => ⟨it.slice.setAtNat i x,it.i⟩,?_,fun _ _ => rfl⟩
  simp [core.slice.iter.IteratorIterMut.next,h]
  constructor
  · rfl
  · funext it x
    cases x <;> rfl

private theorem walk (numbers : alloc.vec.Vec Std.U32) (s : Slice Rec) (inside : ∀ r ∈ s.val, r.payload.val < numbers.val.length) :
    ∀ (xs : List Rec) (i : Nat) (back : core.slice.iter.IterMut Rec → core.slice.iter.IterMut Rec), s.val.drop i = xs →
    i ≤ s.val.length → ∃ last, retain_live_cies_loop ⟨s,i⟩ back numbers = ok (back last) ∧
      last.slice.val = s.val.take i ++ xs.map (moved numbers.val) := by
  intro xs
  induction xs with
  | nil =>
    intro i back start _
    have past := List.drop_eq_nil_iff.mp start
    refine ⟨⟨s,i⟩,LoopRounds.last ?_,by simp [List.take_of_length_le past]⟩
    simp only [retain_live_cies_loop.body,over s i past,bind_ok,uncurry]
  | cons x xs ih =>
    intro i back start le
    have lt : i < s.val.length := by
      by_contra out
      rw [List.drop_eq_nil_of_le (by omega)] at start
      cases start
    have there := inside _ (List.getElem_mem lt)
    rw [List.drop_eq_getElem_cons lt,List.cons.injEq] at start
    obtain ⟨put,step,puts⟩ := next s i lt
    have one := get numbers (UScalar.cast .Usize s.val[i].payload) (by rw [wide]; exact there)
    simp only [wide] at one
    obtain ⟨last,rest,whole⟩ := ih (i+1) (fun im => back (put im (some (moved numbers.val s.val[i])))) start.2 (by omega)
    refine ⟨put last (some (moved numbers.val s.val[i])),(LoopRounds.more ?_).trans rest,?_⟩
    · simp only [retain_live_cies_loop.body,step,bind_ok,uncurry,lift,one,moved,List.getElem?_eq_getElem there,Option.getD_some]
    · have put_ (x : Rec) : (last.slice.setAtNat i x).val = last.slice.val.set i x := by simp [Slice.setAtNat]
      have short : (s.val.take i).length = i := List.length_take_of_le le
      rw [puts,put_,whole,← start.1,List.take_add_one,List.getElem?_eq_getElem lt,List.append_assoc,List.set_append,short,
        ite_eq_right (Nat.lt_irrefl i),Nat.sub_self]
      rfl

/-- **What pruning leaves**, given the numbers: the records and the keys that stay, in order, and each record with the new
number of its CIE. -/
theorem retain_exact (records : alloc.vec.Vec Rec) (keys : alloc.vec.Vec K) (blank numbers : Slice Std.U32)
    (clear : blank.val = List.replicate keys.val.length bald_eh_frame_runs.cies.DEAD)
    (run : bald_eh_frame_runs.cies.renumber Owners.Insts.Bald_eh_frame_runsCiesOwned (alloc.vec.Vec.deref records) blank = ok numbers)
    (size : numbers.val.length = keys.val.length) (inside : ∀ r ∈ records.val, r.payload.val < keys.val.length) :
    ∃ records' keys', retain_live_cies records keys = ok (records',keys') ∧
      records'.val = (records.val.filter (stays numbers.val)).map (moved numbers.val) ∧ keys'.val = survivors numbers.val 0 keys.val := by
  obtain ⟨v,made,is,_⟩ := Straight.result (alloc.vec.from_elem_global_spec core.clone.CloneU32 bald_eh_frame_runs.cies.DEAD
    (alloc.vec.Vec.len keys) rfl)
  have same : v.slice = blank := by
    rw [Slice.eq_iff,clear]
    exact is
  let out : alloc.vec.Vec Std.U32 := ⟨numbers⟩
  have one := kept (K := K) out records.val (fun r m => by change _ < numbers.val.length; rw [size]; exact inside r m)
  have two := keys_kept out keys.val 0#usize (by change 0+_ = numbers.val.length; omega)
  obtain ⟨last,three,whole⟩ := walk out (Slice.from (records.val.filter (stays numbers.val)) ((List.length_filter_le _ _).trans records.property))
    (fun r m => by change _ < numbers.val.length; rw [size]; exact inside r (List.mem_filter.mp (by simpa using m)).1) _ 0 (fun im => im) rfl (Nat.zero_le _)
  have three : retain_live_cies_loop ⟨Slice.from (records.val.filter (stays numbers.val)) ((List.length_filter_le _ _).trans records.property),0⟩
    (fun im => im) out = ok last := three
  have pre : alloc.vec.Vec.retain (retain_live_cies.closure.Insts.CoreOpsFunctionFnMutTupleShared3RecBool K) records out =
      ok ⟨Slice.from (records.val.filter (stays numbers.val)) ((List.length_filter_le _ _).trans records.property)⟩ := by
    unfold alloc.vec.Vec.retain
    rw [one]
    simp only [bind_ok]
    rw [dite_eq_left_of_eq_true (eq_true ((List.length_filter_le _ _).trans records.property))]
    rfl
  have post : ∃ keys' : alloc.vec.Vec K, keys'.val = survivors numbers.val 0 keys.val ∧
      alloc.vec.Vec.retain (retain_live_cies.closure_1.Insts.CoreOpsFunctionFnMutTupleShared4KBool K) keys (out,0#usize) = ok keys' := by
    unfold alloc.vec.Vec.retain
    rw [two]
    simp only [bind_ok]
    rw [dite_eq_left_of_eq_true (eq_true ((survivors_le _ _ _).trans keys.property))]
    exact ⟨_,by simp; rfl,rfl⟩
  obtain ⟨keys',left,drop_⟩ := post
  refine ⟨⟨last.slice⟩,keys',?_,?_,left⟩
  · simp only [retain_live_cies,made,bind_ok,lift,alloc.vec.Vec.deref_mut,same,run,uncurry]
    rw [show (⟨numbers⟩ : alloc.vec.Vec Std.U32) = out from rfl,pre]
    simp only [bind_ok,alloc.vec.IntoIteratorMutVec.into_iter,uncurry]
    rw [three]
    simp only [bind_ok]
    exact (congrArg (fun m => m >>= _) drop_).trans (bind_ok _ _)
  · change last.slice.val = List.map (moved out.val) _
    simpa using whole

#print axioms retain_exact
end FrameRetain
