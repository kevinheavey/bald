import LayoutScriptFlags
import LeastKey
import Straight
import SectionCourse
import LinkReserved

/-! `special_text` finds the first output section called `.text`, for a link without a linker script. The driver then takes the write permission from it, as GNU ld does.
In a link that the claim covers no input gives `.text` that permission (`TextReadOnly`), so this changes nothing. -/
open Aeneas Aeneas.Std Result bald_layout_script_flags
namespace SpecialText
-- The two builds of the crates do not need the same steps.
set_option linter.unusedSimpArgs false
open core.iter.traits.iterator

abbrev Section := bald_layout_merge_types.OutputSection
def titled (s : Section) : Bool := decide (s.name.val.map (·.val) = LinkReserved.ascii ".text")

/-! ## Numbers and items -/

theorem numbered (s : Slice Section) : ∀ (n k : Nat) (c : Std.Usize), s.val.length - k = n → c.val = k → ∃ items : List (Std.Usize × Section),
    IteratorStream.Reads (IteratorEnumerate (IteratorSliceIter Section)).next ⟨⟨s,k⟩,c⟩ items ∧ items.map (fun p => (p.2,p.1.val)) = (s.val.drop k).zipIdx k := by
  intro n
  induction n with
  | zero =>
    intro k c e is
    have over : ¬k < s.val.length := by omega
    refine ⟨[],.nil (j := ⟨⟨s,k⟩,c⟩) ?_,by rw [List.drop_eq_nil_of_le (by omega)]; rfl⟩
    show core.iter.adapters.enumerate.IteratorEnumerate.next (IteratorSliceIter Section) ⟨⟨s,k⟩,c⟩ = _
    unfold core.iter.adapters.enumerate.IteratorEnumerate.next
    simp [core.slice.iter.IteratorSliceIter.next,over]
  | succ n ih =>
    intro k c e is
    have lt : k < s.val.length := by omega
    have room := s.property
    obtain ⟨d,add,is'⟩ : ∃ d : Std.Usize, c + 1#usize = ok d ∧ d.val = k+1 := by
      obtain ⟨d,add,is'⟩ := Straight.result (Usize.add_spec (x := c) (y := 1#usize) (by scalar_tac))
      exact ⟨d,add,by rw [is',is]; rfl⟩
    obtain ⟨items,read,same⟩ := ih (k+1) d (by omega) is'
    refine ⟨(c,s.val[k]) :: items,.cons (j := ⟨⟨s,k+1⟩,d⟩) ?_ read,?_⟩
    · show core.iter.adapters.enumerate.IteratorEnumerate.next (IteratorSliceIter Section) ⟨⟨s,k⟩,c⟩ = _
      unfold core.iter.adapters.enumerate.IteratorEnumerate.next
      simp [core.slice.iter.IteratorSliceIter.next,lt,add]
      rfl
    · rw [List.drop_eq_getElem_cons lt,List.zipIdx_cons,List.map_cons,same,is]

private theorem equal (l : List (Std.U8 × Std.U8)) : List.allM (fun (x,y) => core.cmp.PartialEqU8.eq x y) l = (ok (l.all fun p => p.1.val == p.2.val) : Result Bool) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    have here : core.cmp.PartialEqU8.eq p.1 p.2 = ok (p.1.val == p.2.val) := by
      change ok (decide (p.1 = p.2)) = _
      congr 1
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq,beq_iff_eq]
      exact ⟨fun h => h ▸ rfl,UScalar.eq_of_val_eq⟩
    rw [List.allM_cons,List.all_cons]
    show (core.cmp.PartialEqU8.eq p.1 p.2 >>= _) = _
    rw [here,bind_tc_ok]
    cases p.1.val == p.2.val
    · rfl
    · simpa using ih

theorem tested {n : Std.Usize} (s : Slice Std.U8) (a : Std.Array Std.U8 n) : core.array.equality.SliceArray.eq core.cmp.PartialEqU8 s a = ok (decide (s.val.map (·.val) = a.val.map (·.val))) := by
  unfold core.array.equality.SliceArray.eq
  split
  · rename_i len
    rw [equal]
    congr 1
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    generalize s.val = x at len
    generalize a.val = y at len
    clear s a
    induction x generalizing y with
    | nil => cases y with
      | nil => simp
      | cons => simp at len
    | cons c x ih => cases y with
      | nil => simp at len
      | cons d y => simp only [List.zip_cons_cons,List.all_cons,Bool.and_eq_true,beq_iff_eq,List.map_cons,List.cons.injEq,ih y (by simpa using len)]
  · rename_i len
    refine congrArg ok (Eq.symm (decide_eq_false fun h => len ?_))
    simpa using congrArg List.length h

theorem pair_cmp (a b : Std.Usize × Std.Usize) (same : a.1 = b.1) : ∃ c, (Pair.Insts.CoreCmpOrd core.cmp.OrdUsize core.cmp.OrdUsize).cmp a b = ok c ∧ (c = .gt ↔ b.2.val < a.2.val) := by
  refine ⟨compare a.2.val b.2.val,?_,Nat.compare_eq_gt⟩
  have part (x y : Std.Usize) : core.cmp.impls.OrdUsize.cmp x y = compare x.val y.val := rfl
  show core.tuple.OrdPair.cmp core.cmp.OrdUsize core.cmp.OrdUsize a b = _
  simp only [core.tuple.OrdPair.cmp,liftFun2,part,bind_tc_ok,same]
  simp

/-- **The first `.text`**, or nothing if there is none. -/
theorem text_exact (outsecs : Slice Section) (plain : ∀ s ∈ outsecs.val, s.script_command = none) (small : outsecs.val.length < 2^32) :
    ∃ r, special_text outsecs = ok r ∧ match r with
      | none => ∀ s ∈ outsecs.val, titled s = false
      | some id => ∃ s, outsecs.val[UScalar.val (ty := .U32) id]? = some s ∧ titled s = true ∧ ∀ (j : Nat) t, j < UScalar.val (ty := .U32) id → outsecs.val[j]? = some t → titled t = false := by
  obtain ⟨items,read,same⟩ := numbered outsecs _ 0 0#usize rfl rfl
  have at_ (p : Std.Usize × Section) : p ∈ items → outsecs.val[p.1.val]? = some p.2 := fun m => by
    have m : (p.2,p.1.val) ∈ (outsecs.val.drop 0).zipIdx 0 := same ▸ List.mem_map_of_mem (f := fun p : Std.Usize × Section => (p.2,p.1.val)) m
    simpa using List.mem_zipIdx_iff_getElem?.mp m
  have back {j : Nat} {t : Section} (f : outsecs.val[j]? = some t) : ∃ p ∈ items, p.2 = t ∧ p.1.val = j := by
    have m : (t,j) ∈ (outsecs.val.drop 0).zipIdx 0 := List.mem_zipIdx_iff_getElem?.mpr (by simpa using f)
    rw [← same] at m
    obtain ⟨p,mp,e⟩ := List.mem_map.mp m
    exact ⟨p,mp,congrArg Prod.fst e,congrArg Prod.snd e⟩
  have test (p : Std.Usize × Section) : special_text.closure.Insts.CoreOpsFunctionFnMutTupleShared2PairUsizeShared1OutputSectionBool.call_mut () p = ok (titled p.2,()) := by
    obtain ⟨i,s⟩ := p
    unfold special_text.closure.Insts.CoreOpsFunctionFnMutTupleShared2PairUsizeShared1OutputSectionBool.call_mut
    simp only [alloc.boxed.AsRefBox.as_ref,bind_ok,tested]
    have word : (Array.make 5#usize [46#u8,116#u8,101#u8,120#u8,116#u8] : Std.Array Std.U8 5#usize).val.map (·.val) = LinkReserved.ascii ".text" := by decide +kernel
    rw [word]; rfl
  have read := IteratorStream.filter _ special_text.closure.Insts.CoreOpsFunctionFnMutTupleShared2PairUsizeShared1OutputSectionBool () (fun p => titled p.2) test read
  obtain ⟨r,run,best⟩ := LeastKey.least _ (Pair.Insts.CoreCmpOrd core.cmp.OrdUsize core.cmp.OrdUsize) special_text.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2PairUsizeShared1OutputSectionPairUsizeUsize
    () (fun p => (core.num.Usize.MAX,p.1)) (fun p q => p.1.val < q.1.val) (fun _ _ _ => Nat.lt_trans) (fun _ => Nat.lt_irrefl _) (fun _ _ _ h g => by omega) read
    (fun p mp => by
      obtain ⟨i,s⟩ := p
      have none_ := plain s (List.mem_of_getElem? (at_ _ (List.mem_filter.mp mp).1))
      show special_text.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2PairUsizeShared1OutputSectionPairUsizeUsize.call_mut () (i,s) = _
      unfold special_text.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2PairUsizeShared1OutputSectionPairUsizeUsize.call_mut bald_layout_merge_types.OutputSection.script_index bald_layout_merge_types.OutputSection.script_id
      simp [none_,core.option.Option.filter,core.option.Option.map,core.option.Option.unwrap_or,lift])
    fun p _ q _ => pair_cmp _ _ rfl
  have whole : special_text outsecs = core.option.Option.map special_text.closure_2.Insts.CoreOpsFunctionFnOnceTuplePairUsizeShared1OutputSectionOutputSectionId r () := by
    unfold special_text
    simp only [core.slice.Slice.iter,Iterator.enumerate.trait_default,Iterator.enumerate.default,Iterator.filter.default,bind_ok]
    exact Straight.pass run _
  rw [whole]
  cases r with
  | none =>
    refine ⟨none,rfl,fun s m => ?_⟩
    obtain ⟨j,f⟩ := List.mem_iff_getElem?.mp m
    obtain ⟨p,mp,rfl,-⟩ := back f
    have empty_ : items.filter (fun p => titled p.2) = [] := best
    exact Bool.eq_false_iff.mpr fun yes => absurd (List.mem_filter.mpr ⟨mp,yes⟩) (by rw [empty_]; exact List.not_mem_nil)
  | some m =>
    obtain ⟨mem,first⟩ := best
    obtain ⟨mi,yes⟩ := List.mem_filter.mp mem
    have here := at_ m mi
    have low : m.1.val < outsecs.val.length := (List.getElem?_eq_some_iff.mp here).1
    obtain ⟨id,go,is⟩ : ∃ id, bald_layout_merge_types.OutputSectionId.from_usize_unchecked m.1 = ok id ∧ UScalar.val (ty := .U32) id = m.1.val := by
      have narrow : (UScalar.cast .U32 m.1 : Std.U32).val = m.1.val := by
        rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (Nat.lt_trans low small)
      refine ⟨UScalar.cast .U32 m.1,?_,narrow⟩
      unfold bald_layout_merge_types.OutputSectionId.from_usize_unchecked
      have top : (UScalar.cast .Usize core.num.U32.MAX : Std.Usize).val = 2^32 - 1 := by
        have max_ : (core.num.U32.MAX : Std.U32).val = 2^32 - 1 := by simp [core.num.U32.MAX]; rfl
        rw [UScalar.cast_val_eq,max_]
        refine Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by decide : 2^32 - 1 < 2^32) (Nat.pow_le_pow_right (by decide) ?_))
        rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits,h]
      have le : m.1 ≤ (UScalar.cast .Usize core.num.U32.MAX : Std.Usize) := by
        show m.1.val ≤ _
        rw [top]; omega
      simp only [lift,bind_ok,massert,le,ite_true]
    refine ⟨some id,?_,m.2,by rw [is]; exact here,yes,fun j t lt f => ?_⟩
    · show (do let x ← bald_layout_merge_types.OutputSectionId.from_usize_unchecked m.1; ok (some x)) = _
      rw [go,bind_tc_ok]
    · obtain ⟨p,mp,rfl,rfl⟩ := back f
      exact Bool.eq_false_iff.mpr fun title => first p (List.mem_filter.mpr ⟨mp,title⟩) (by rw [is] at lt; exact lt)

/-! ## The step of the driver -/

open SectionCourse (Sec Step)

/-- `prepare` takes the write permission from this section. -/
def taken (r : Option bald_layout_merge_types.OutputSectionId) (outs : List Section) : List Section :=
  match r with
  | none => outs
  | some id => outs.modify (UScalar.val (ty := .U32) id) fun s => {s with flags := s.flags &&& ~~~1#u64}

def sec (s : Section) : Sec := ⟨s.name.val.map (·.val),s.size.val,s.align.val,s.flags.val,s.sh_type.val⟩

/-- **The step changes nothing if `.text` isn't writable.** -/
theorem text_step (outsecs : Slice Section) (plain : ∀ s ∈ outsecs.val, s.script_command = none) (small : outsecs.val.length < 2^32)
    (quiet : ∀ s ∈ outsecs.val, titled s = true → s.flags.val.testBit 0 = false) :
    ∃ r, special_text outsecs = ok r ∧ taken r outsecs.val = outsecs.val ∧ Step (outsecs.val.map sec) ((taken r outsecs.val).map sec) (fun _ => 0) [] := by
  obtain ⟨r,run,is⟩ := text_exact outsecs plain small
  have same : taken r outsecs.val = outsecs.val := by
    cases r with
    | none => rfl
    | some id =>
      obtain ⟨s,here,yes,-⟩ := is
      have off := quiet s (List.mem_of_getElem? here) yes
      refine List.ext_getElem? fun k => ?_
      show (outsecs.val.modify _ _)[k]? = _
      rw [List.getElem?_modify]
      by_cases e : UScalar.val (ty := .U32) id = k
      · subst e
        rw [here]
        have keep : s.flags &&& ~~~1#u64 = s.flags := by
          rw [UScalar.eq_equiv_bv_eq]
          show s.flags.bv &&& ~~~(1#64) = s.flags.bv
          refine BitVec.eq_of_getLsbD_eq fun i low => ?_
          rw [BitVec.getLsbD_and,BitVec.getLsbD_not]
          by_cases z : i = 0
          · subst z
            have off : s.flags.bv.getLsbD 0 = false := off
            rw [off]; rfl
          · simp [low,z]
        rw [Option.map_eq_map,Option.map_some,ite_eq_left rfl,keep]
      · simp [e]
  exact ⟨r,run,same,by rw [same]; exact .same _⟩

/-- A `.data`, and two sections called `.text`, as a script can make them. The first is taken. -/
def named (n : List Std.U8) (few : n.length ≤ 5) (flags : Std.U64) : Section :=
  { «name» := .from n (by scalar_tac), flags, sh_type := 1#u32, script_command := none, align := 16#u64, size := 24#u64, entsize := 0#u64, addr := 0#u64, lma := 0#u64, offset := 0#u64, rank := 0#u16
    mbind_node := 0#u16, inputs := 1#u8, script_name_primary := false, backend_metadata := 0#u8, script_input_policy := 0#u8 }
def few : Slice Section := .from [named [46#u8,100#u8,97#u8,116#u8,97#u8] (by decide) 3#u64,named [46#u8,116#u8,101#u8,120#u8,116#u8] (by decide) 6#u64] (by simp; scalar_tac)

theorem example_text : ∃ id s, special_text few = ok (some id) ∧ few.val[UScalar.val (ty := .U32) id]? = some s ∧ titled s = true ∧ taken (some id) few.val = few.val := by
  obtain ⟨r,run,same,-⟩ := text_step few (by decide +kernel) (by show 2 < 2^32; decide) (by decide +kernel)
  obtain ⟨r',run',is⟩ := text_exact few (by decide +kernel) (by show 2 < 2^32; decide)
  obtain rfl : r = r' := by simpa using run.symm.trans run'
  cases r with
  | none => exact absurd is (by show ¬∀ s ∈ few.val, titled s = false; decide +kernel)
  | some id => obtain ⟨s,here,yes,-⟩ := is; exact ⟨id,s,run,here,yes,same⟩

#print axioms text_exact
#print axioms example_text
#print axioms text_step
end SpecialText
