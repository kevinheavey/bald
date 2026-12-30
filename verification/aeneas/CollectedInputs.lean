import LayoutBinMergeFinish
import MergeJoined
import MapRun
import FinishRows

/-! `collect_merge_inputs` lists the sections that the classification sends to the merged strings and constants, file after file, each once. -/
open Aeneas Aeneas.Std Result PartialLoop
namespace bald_layout_bin_merge_finish
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open bald_input_types (InputSectionId)
open bald_layout_bin_active_set (ActiveSet ActiveIter PreSec)
open _root_.bald_layout_bin_merge_finish.bald_layout_bin_merge_dedup (collect_merge_inputs)
open Aeneas.Std.core.iter.traits.iterator (Iterator)
variable {σ : Type} [Foreign σ] [Calls σ]

/-- One word for each section that the classification kept: its number, and its class in the low 8 bits. -/
def wordsOf : ActiveSet → List Nat
  | .Packed words => words.val.map (·.val)
  | .Wide words => words.val.map (·.val)

/-- The sections to merge -/
def mergedIn (a : ActiveSet) : List Nat := ((wordsOf a).filter fun w => w % 256 == 252).map (· / 256)

def Reads (w : Nat) (r : Std.Usize × PreSec) : Prop := r.1.val = w / 256 ∧ (r.2 = .Merge ↔ w % 256 = 252)

private theorem unpacked_ends (c : Std.U8) : ∃ p, PreSec.unpacked c = ok p ∧ (p = .Merge ↔ c.val = 252) := by
  unfold PreSec.unpacked
  split
  · exact ⟨_,rfl,iff_of_false (fun no => by cases no) (by decide)⟩
  · exact ⟨_,rfl,iff_of_true rfl (by decide)⟩
  · exact ⟨_,rfl,iff_of_false (fun no => by cases no) (by decide)⟩
  · exact ⟨_,rfl,iff_of_false (fun no => by cases no) (by decide)⟩
  · exact ⟨_,rfl,iff_of_false (fun no => by cases no) (by decide)⟩
  · rename_i no _ _ _
    refine ⟨_,rfl,by simp,fun is => absurd (UScalar.eq_of_val_eq is) no⟩

private theorem shifted (w : Std.U64) (small : w.val / 256 < 2^32) : ∃ i, w >>> 8#i32 = ok i ∧ Std.U64.wrapping_shr w (IScalar.hcast .U32 8#i32) = i ∧ (UScalar.cast .Usize i).val = w.val / 256 := by
  refine ⟨_,Straight.shr w 8#i32 (by decide),Straight.shrU64 w 8#i32 (by decide),?_⟩
  have eq : (⟨w.bv >>> (8#i32 : Std.I32).toNat⟩ : Std.U64).val = w.val / 256 := by
    show (w.bv >>> (8#i32 : Std.I32).toNat).toNat = _
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]; rfl
  rw [UScalar.cast_val_eq,eq]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide) (by rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits,h])))

private theorem read_one (w : Std.U64) (small : w.val / 256 < 2^32) : ∃ i p, w >>> 8#i32 = ok i ∧ Std.U64.wrapping_shr w (IScalar.hcast .U32 8#i32) = i ∧
    PreSec.unpacked (UScalar.cast .U8 w) = ok p ∧ Reads w.val (UScalar.cast .Usize i,p) := by
  obtain ⟨i,h1,h2,h3⟩ := shifted w small
  obtain ⟨p,h4,h5⟩ := unpacked_ends (UScalar.cast .U8 w)
  refine ⟨i,p,h1,h2,h4,h3,h5.trans ?_⟩
  rw [UScalar.cast_val_eq]
  rfl

private theorem next_is (it : ActiveIter) : Iterator.next ActiveIter.Insts.CoreIterTraitsIteratorIteratorPairUsizePreSec it =
    bald_layout_bin_active_set.ActiveIter.Insts.CoreIterTraitsIteratorIteratorPairUsizePreSec.next it := rfl

private theorem packed_yields (s : Slice Std.U32) (small : ∀ w ∈ s.val, w.val / 256 < 2^32) : ∀ (l : List Std.U32) (n : Nat), s.val.drop n = l → ∃ xs,
    ActiveIter.Insts.CoreIterTraitsIteratorIteratorPairUsizePreSec.Yields (.Packed ⟨s,n⟩) xs ∧ List.Forall₂ Reads (l.map (·.val)) xs := by
  intro l
  induction l with
  | nil =>
    intro n rest
    have done_ : s.val.length ≤ n := List.drop_eq_nil_iff.mp rest
    refine ⟨[],.nil (t := .Packed ⟨s,n⟩) ?_,.nil⟩
    rw [next_is]
    unfold bald_layout_bin_active_set.ActiveIter.Insts.CoreIterTraitsIteratorIteratorPairUsizePreSec.next
    simp [core.slice.iter.IteratorSliceIter.next,Nat.not_lt.mpr done_,core.option.Try.branch,core.option.FromResidual.from_residual]
  | cons w l ih =>
    intro n rest
    have at_ : s.val[n]? = some w := by rw [← List.head?_drop,rest]; rfl
    obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp at_
    have took : core.slice.iter.IteratorSliceIter.next ⟨s,n⟩ = ok (some w,⟨s,n+1⟩) := by
      unfold core.slice.iter.IteratorSliceIter.next
      rw [dite_eq_left (show n < s.len.val by simpa using lt)]
      exact congrArg (fun x => ok (some x,(⟨s,n+1⟩ : core.slice.iter.Iter _))) eq
    obtain ⟨xs,yields,all⟩ := ih (n+1) (by rw [← List.drop_drop,rest]; rfl)
    have wide : (UScalar.cast .U64 w : Std.U64).val = w.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le w.hBounds (by decide))
    obtain ⟨i,p,h1,h2,h3,h4⟩ := read_one (UScalar.cast .U64 w) (by rw [wide]; exact small w (List.mem_of_getElem? at_))
    rw [wide] at h4
    refine ⟨_ :: xs,.cons (t := .Packed ⟨s,n+1⟩) ?_ yields,.cons h4 all⟩
    rw [next_is]
    unfold bald_layout_bin_active_set.ActiveIter.Insts.CoreIterTraitsIteratorIteratorPairUsizePreSec.next
    simp [took,core.option.Try.branch,lift,h1,h2,h3]

private theorem wide_yields (s : Slice Std.U64) (small : ∀ w ∈ s.val, w.val / 256 < 2^32) : ∀ (l : List Std.U64) (n : Nat), s.val.drop n = l → ∃ xs,
    ActiveIter.Insts.CoreIterTraitsIteratorIteratorPairUsizePreSec.Yields (.Wide ⟨s,n⟩) xs ∧ List.Forall₂ Reads (l.map (·.val)) xs := by
  intro l
  induction l with
  | nil =>
    intro n rest
    have done_ : s.val.length ≤ n := List.drop_eq_nil_iff.mp rest
    refine ⟨[],.nil (t := .Wide ⟨s,n⟩) ?_,.nil⟩
    rw [next_is]
    unfold bald_layout_bin_active_set.ActiveIter.Insts.CoreIterTraitsIteratorIteratorPairUsizePreSec.next
    simp [core.slice.iter.IteratorSliceIter.next,Nat.not_lt.mpr done_,core.option.Try.branch,core.option.FromResidual.from_residual]
  | cons w l ih =>
    intro n rest
    have at_ : s.val[n]? = some w := by rw [← List.head?_drop,rest]; rfl
    obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp at_
    have took : core.slice.iter.IteratorSliceIter.next ⟨s,n⟩ = ok (some w,⟨s,n+1⟩) := by
      unfold core.slice.iter.IteratorSliceIter.next
      rw [dite_eq_left (show n < s.len.val by simpa using lt)]
      exact congrArg (fun x => ok (some x,(⟨s,n+1⟩ : core.slice.iter.Iter _))) eq
    obtain ⟨xs,yields,all⟩ := ih (n+1) (by rw [← List.drop_drop,rest]; rfl)
    obtain ⟨i,p,h1,h2,h3,h4⟩ := read_one w (small w (List.mem_of_getElem? at_))
    refine ⟨_ :: xs,.cons (t := .Wide ⟨s,n+1⟩) ?_ yields,.cons h4 all⟩
    rw [next_is]
    unfold bald_layout_bin_active_set.ActiveIter.Insts.CoreIterTraitsIteratorIteratorPairUsizePreSec.next
    simp [took,core.option.Try.branch,lift,h1,h2,h3]

theorem active_yields (a : ActiveSet) (small : ∀ w ∈ wordsOf a, w / 256 < 2^32) : ∃ it xs, ActiveSet.iter a = ok it ∧
    ActiveIter.Insts.CoreIterTraitsIteratorIteratorPairUsizePreSec.Yields it xs ∧ List.Forall₂ Reads (wordsOf a) xs := by
  cases a with
  | Packed s =>
    obtain ⟨xs,h1,h2⟩ := packed_yields s (fun w mw => small _ (List.mem_map_of_mem mw)) s.val 0 rfl
    exact ⟨_,xs,by simp [ActiveSet.iter,core.slice.Slice.iter],h1,h2⟩
  | Wide s =>
    obtain ⟨xs,h1,h2⟩ := wide_yields s (fun w mw => small _ (List.mem_map_of_mem mw)) s.val 0 rfl
    exact ⟨_,xs,by simp [ActiveSet.iter,core.slice.Slice.iter],h1,h2⟩

private theorem merge_filter {ws : List Nat} {xs : List (Std.Usize × PreSec)} (all : List.Forall₂ Reads ws xs) :
    (xs.filter fun r => match r.2 with | .Merge => true | _ => false).map (·.1.val) = (ws.filter fun w => w % 256 == 252).map (· / 256) := by
  induction all with
  | nil => rfl
  | @cons w r ws xs one _ ih =>
    obtain ⟨n,c⟩ := r
    obtain ⟨h1,h2⟩ := one
    dsimp only at h1 h2
    by_cases is : w % 256 = 252
    · obtain rfl := h2.mpr is
      simp [is,h1,ih]
    · have no : c ≠ .Merge := fun e => is (h2.mp e)
      cases c <;> simp_all

private theorem numbered_ (a b : Std.Usize) (sa : a.val < 2^32) (sb : b.val < 2^32) : Gives (InputSectionId.from_usize_unchecked a b) fun x => x.file.val = a.val ∧ x.section.val = b.val := by
  have cut {v : Std.Usize} (h : v.val < 2^32) : (UScalar.cast .U32 v : Std.U32).val = v.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt h
  unfold InputSectionId.from_usize_unchecked
  refine Gives.step fun f f_ => Gives.step fun s s_ => ?_
  unfold bald_input_types.FileId.from_usize_unchecked at f_
  unfold bald_input_types.SectionId.from_usize_unchecked at s_
  have f_ : f = UScalar.cast .U32 a := by
    simp only [lift,bind_ok] at f_
    first
      | (obtain ⟨_,_,f_⟩ := bound (m := massert _) f_; exact (Result.ok_injective f_).symm)
      | exact (Result.ok_injective f_).symm
  have s_ : s = UScalar.cast .U32 b := by
    simp only [lift,bind_ok] at s_
    first
      | (obtain ⟨_,_,s_⟩ := bound (m := massert _) s_; exact (Result.ok_injective s_).symm)
      | exact (Result.ok_injective s_).symm
  subst f_; subst s_
  exact Gives.ret ⟨cut sa,cut sb⟩

omit [Calls σ] in
theorem file_collected (k : Std.Usize) (p : bald_layout_bin_classify.PreFile) (few : k.val < 2^32) (small : ∀ w ∈ wordsOf p.active, w / 256 < 2^32) :
    Gives (collect_merge_inputs.closure.Insts.CoreOpsFunctionFnTuplePairUsizeShared4PreFileVecInputSectionId.call none (k,p))
      fun v => v.val.map (fun x => (x.file.val,x.section.val)) = (mergedIn p.active).map (k.val,·) := by
  unfold collect_merge_inputs.closure.Insts.CoreOpsFunctionFnTuplePairUsizeShared4PreFileVecInputSectionId.call
  obtain ⟨it,xs,run,yields,all⟩ := active_yields p.active small
  simp only [core.option.Option.and_then,run,bind_ok,core.iter.traits.iterator.Iterator.filter.default,core.iter.traits.iterator.Iterator.map.default]
  intro v made
  simp only [core.iter.traits.iterator.Iterator.collect.default,alloc.vec.FromIteratorVec.from_iter,core.iter.traits.collect.IntoIterator.Blanket.into_iter,bind_ok] at made
  obtain ⟨it',first_,made⟩ := bound made
  obtain rfl := Result.ok_injective (run.symm.trans first_)
  obtain ⟨l,listed,made⟩ := bound made
  split at made
  swap
  · simp at made
  obtain rfl := Result.ok_injective made
  have kept := yields.filter collect_merge_inputs.closure.closure_1.Insts.CoreOpsFunctionFnMutTupleShared10PairUsizePreSecBool none
    (fun r => match r.2 with | .Merge => true | _ => false) (fun r _ => by
      obtain ⟨n,c⟩ := r
      show collect_merge_inputs.closure.closure_1.Insts.CoreOpsFunctionFnMutTupleShared10PairUsizePreSecBool.call_mut none (n,c) = _
      unfold collect_merge_inputs.closure.closure_1.Insts.CoreOpsFunctionFnMutTupleShared10PairUsizePreSecBool.call_mut
      cases c <;> simp [core.option.Option.is_some_and])
  obtain ⟨ys,each,eq⟩ := MapRun.collected (fn := collect_merge_inputs.closure.closure_2.Insts.CoreOpsFunctionFnMutTuplePairUsizePreSecInputSectionId) (f := k) (fun {x o f'} call => by
    replace call : collect_merge_inputs.closure.closure_2.Insts.CoreOpsFunctionFnMutTuplePairUsizePreSecInputSectionId.call_mut k x = ok (o,f') := call
    unfold collect_merge_inputs.closure.closure_2.Insts.CoreOpsFunctionFnMutTuplePairUsizePreSecInputSectionId.call_mut at call
    obtain ⟨_,_,call⟩ := bound call
    exact (congrArg Prod.snd (Result.ok_injective call)).symm) kept listed
  unfold mergedIn
  rw [← merge_filter all,show (alloc.vec.Vec.from l ‹_›).val = l by simp,eq]
  clear eq listed kept
  simp only [List.reverse_nil,List.nil_append,List.map_map]
  have low : ∀ r ∈ xs, r.1.val < 2^32 := fun r mr => by
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp mr
    obtain ⟨w,hw,h,_⟩ := _root_.bald_layout_bin_merge_dedup.forall_at all.flip j r hj
    rw [h]; exact small w (List.mem_of_getElem? hw)
  have low : ∀ r ∈ xs.filter fun r => match r.2 with | .Merge => true | _ => false, r.1.val < 2^32 := fun r mr => low r (List.mem_of_mem_filter mr)
  revert low each
  generalize (xs.filter fun r => match r.2 with | .Merge => true | _ => false) = zs
  intro each low
  induction each with
  | nil => rfl
  | @cons r y zs ys one _ ih =>
    obtain ⟨n,c⟩ := r
    replace one : collect_merge_inputs.closure.closure_2.Insts.CoreOpsFunctionFnMutTuplePairUsizePreSecInputSectionId.call_mut k (n,c) = ok (y,k) := one
    unfold collect_merge_inputs.closure.closure_2.Insts.CoreOpsFunctionFnMutTuplePairUsizePreSecInputSectionId.call_mut at one
    obtain ⟨x,made,one⟩ := bound one
    obtain rfl : x = y := congrArg Prod.fst (Result.ok_injective one)
    obtain ⟨h1,h2⟩ := numbered_ k n few (low _ (List.mem_cons_self ..)) x made
    simp only [List.map_cons,Function.comp_apply,h1,h2,ih fun r mr => low r (List.mem_cons_of_mem _ mr)]

omit [Calls σ] in
/-- **The merge inputs are the sections with the class for it**, in the order of the files and of the words of each. -/
theorem collected (par : bald_par.Par) (pre : bald_layout_bin_classify.PreClass) (few : pre.per_file.val.length ≤ 2^32) (small : ∀ p ∈ pre.per_file.val, ∀ w ∈ wordsOf p.active, w / 256 < 2^32) :
    Gives (collect_merge_inputs par pre none) fun v => v.val.map (fun x => (x.file.val,x.section.val)) =
      (pre.per_file.val.zipIdx.map fun (p,k) => (mergedIn p.active).map (k,·)).flatten := by
  unfold collect_merge_inputs
  refine Gives.step fun i i_ => Gives.step fun e e_ => Gives.step fun m m_ => Gives.step fun lists lists_ => ?_
  obtain rfl := (show (⟨par,pre.per_file.slice⟩ : rayon.slice.Iter bald_layout_bin_classify.PreFile) = i from Result.ok_injective i_)
  obtain rfl := (show (⟨⟨par,pre.per_file.slice⟩⟩ : rayon.iter.enumerate.Enumerate (rayon.slice.Iter bald_layout_bin_classify.PreFile)) = e from Result.ok_injective e_)
  obtain rfl := (show (⟨⟨⟨par,pre.per_file.slice⟩⟩,none⟩ : rayon.iter.map.Map _ _) = m from Result.ok_injective m_)
  obtain ⟨count,each⟩ := _root_.bald_layout_bin_merge_dedup.enumerated _ _ par pre.per_file.slice lists_
  have count : lists.val.length = pre.per_file.val.length := count
  have each : ∀ (j : Nat) p, pre.per_file.val[j]? = some p → _ := each
  intro v ran
  replace ran : (do let parts ← lists.deref.val.mapM fun v => ok v.deref; bald_par.vec (parts.flatMap (·.val))) = ok v := ran
  have parts (l : List (alloc.vec.Vec InputSectionId)) : l.mapM (fun v => (ok v.deref : Result (Slice InputSectionId))) = ok (l.map (·.deref)) := by
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.mapM_cons,ih]; simp only [bind_pure_comp]; simp; rw [map_eq_pure_bind]; exact bind_ok _ _
  rw [parts,bind_ok] at ran
  have v_ : v.val = lists.val.flatMap (·.val) := by
    have := (vec_ends (l := (lists.deref.val.map (·.deref)).flatMap (·.val)) (by
      unfold bald_par.vec at ran
      split at ran
      · assumption
      · simp at ran)).gives' v ran
    rw [this,_root_.bald_layout_bin_merge_dedup.read_vec,List.flatMap_map]
    simp only [_root_.bald_layout_bin_merge_dedup.read_vec]
  rw [v_,List.flatMap,List.map_flatten,List.map_map]
  congr 1
  refine List.ext_getElem? fun k => ?_
  rw [List.getElem?_map,List.getElem?_map,List.getElem?_zipIdx]
  by_cases lt : k < pre.per_file.val.length
  · have at_ := List.getElem?_eq_getElem lt
    obtain ⟨i,y,rfl,hy,call⟩ := each k _ at_
    have mem := List.mem_of_getElem? at_
    rw [hy,at_]
    simp only [Option.map_some,Function.comp_apply,Nat.zero_add]
    exact congrArg some (file_collected i _ (by omega) (small _ mem) y call)
  · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]; rfl

omit [Calls σ] in
/-- If the words of a file have different sections, each input is there once, and it is a section with this class. -/
theorem listed (par : bald_par.Par) (pre : bald_layout_bin_classify.PreClass) (few : pre.per_file.val.length ≤ 2^32) (small : ∀ p ∈ pre.per_file.val, ∀ w ∈ wordsOf p.active, w / 256 < 2^32)
    (apart : ∀ p ∈ pre.per_file.val, ((wordsOf p.active).map (· / 256)).Nodup) :
    Gives (collect_merge_inputs par pre none) fun v => v.val.Nodup ∧
      ∀ x : InputSectionId, x ∈ v.val ↔ ∃ p w, pre.per_file.val[x.file.val]? = some p ∧ w ∈ wordsOf p.active ∧ w / 256 = x.section.val ∧ w % 256 = 252 := by
  intro v ran
  have all := collected par pre few small v ran
  have mine (a b : Nat) : (a,b) ∈ (pre.per_file.val.zipIdx.map fun (p,k) => (mergedIn p.active).map (k,·)).flatten ↔ ∃ p w, pre.per_file.val[a]? = some p ∧ w ∈ wordsOf p.active ∧ w / 256 = b ∧ w % 256 = 252 := by
    simp only [List.mem_flatten,List.mem_map,Prod.exists,List.mk_mem_zipIdx_iff_getElem?,mergedIn,List.mem_filter,beq_iff_eq]
    constructor
    · rintro ⟨_,⟨p,k,at_,rfl⟩,mem⟩
      obtain ⟨n,mn,eq⟩ := List.mem_map.mp mem
      obtain ⟨w,kept,rfl⟩ := List.mem_map.mp mn
      obtain ⟨mw,class_⟩ := List.mem_filter.mp kept
      have class_ : w % 256 = 252 := by simpa using class_
      simp only [Prod.mk.injEq] at eq
      obtain ⟨rfl,rfl⟩ := eq
      exact ⟨p,w,at_,mw,rfl,class_⟩
    · rintro ⟨p,w,at_,mw,rfl,class_⟩
      exact ⟨_,⟨p,a,at_,rfl⟩,List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨w,List.mem_filter.mpr ⟨mw,by simpa using class_⟩,rfl⟩,rfl⟩⟩
  refine ⟨List.Nodup.of_map (fun x : InputSectionId => (x.file.val,x.section.val)) ?_,fun x => ?_⟩
  · rw [all,List.nodup_flatten]
    refine ⟨fun l ml => ?_,?_⟩
    · obtain ⟨⟨p,k⟩,mp,rfl⟩ := List.mem_map.mp ml
      have mp := List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp mp)
      exact ((apart p mp).sublist (List.filter_sublist.map _)).map fun _ _ e => congrArg Prod.snd e
    · refine List.pairwise_map.mpr (List.pairwise_iff_getElem.mpr fun i j li lj lt => ?_)
      simp only [List.getElem_zipIdx]
      refine List.disjoint_left.mpr fun y my my' => ?_
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp my
      obtain ⟨_,_,eq⟩ := List.mem_map.mp my'
      have := congrArg Prod.fst eq
      dsimp only at this
      omega
  · rw [← mine,← all]
    constructor
    · exact fun mx => List.mem_map_of_mem mx
    · intro mx
      obtain ⟨y,my,eq⟩ := List.mem_map.mp mx
      simp only [Prod.mk.injEq] at eq
      obtain rfl : y = x := by
        obtain ⟨f,s⟩ := x
        obtain ⟨f',s'⟩ := y
        exact congr (congrArg InputSectionId.mk (UScalar.eq_of_val_eq eq.1)) (UScalar.eq_of_val_eq eq.2)
      exact my

#print axioms collected
#print axioms listed
end bald_layout_bin_merge_finish
