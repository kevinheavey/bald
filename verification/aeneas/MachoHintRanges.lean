import MachoHintFind

/-! `code_ranges` lists the code sections of an object by their addresses. -/
open Aeneas Aeneas.Std Result bald_macho_loh
open core.iter.traits.iterator
open MachoHintFind (Row)
namespace MachoHintRanges
set_option linter.unusedSimpArgs false

abbrev Sect := bald_macho_input.MachoSection

/-- S_ATTR_PURE_INSTRUCTIONS. -/
def code (s : Sect) : Bool := (s.flags &&& bald_macho_types.S_ATTR_PURE_INSTRUCTIONS) != 0#u32

/-- A section as `(start, end, index)`. -/
def row (x : Std.Usize × Sect) : Option Row := (U64.checked_add x.2.addr x.2.size).map fun e => (x.2.addr,e,x.1)

/-- The strict order of such triples. -/
def before (a b : Row) : Bool := decide (a.1.val < b.1.val ∨ a.1.val = b.1.val ∧ (a.2.1.val < b.2.1.val ∨ a.2.1.val = b.2.1.val ∧ a.2.2.val < b.2.2.val))

private theorem order : core.slice.Slice.SortOrder (TupleVUT.Insts.CoreCmpOrd core.cmp.OrdU64 core.cmp.OrdU64 core.cmp.OrdUsize) before := by
  refine ⟨?_,?_,?_⟩
  · rintro ⟨a,b,c⟩ ⟨x,y,z⟩
    have part (x y : Std.U64) : core.cmp.impls.PartialOrdU64.partial_cmp x y = some (compare x.val y.val) := rfl
    have part' (x y : Std.Usize) : core.cmp.impls.PartialOrdUsize.partial_cmp x y = some (compare x.val y.val) := rfl
    show core.cmp.PartialOrd.lt_body (core.tuple.PartialOrdTriple.partial_cmp core.cmp.OrdU64.partialOrdInst core.cmp.OrdU64.partialOrdInst
      core.cmp.OrdUsize.partialOrdInst) (a,b,c) (x,y,z) = _
    simp only [core.cmp.PartialOrd.lt_body,core.tuple.PartialOrdTriple.partial_cmp,core.tuple.PartialOrdPair.partial_cmp,before,liftFun2,lift,
      part,part',bind_ok]
    rcases Nat.lt_trichotomy a.val x.val with h | h | h
    · simp [Nat.compare_eq_lt.mpr h,h]
    · rcases Nat.lt_trichotomy b.val y.val with k | k | k
      · simp [Nat.compare_eq_eq.mpr h,Nat.compare_eq_lt.mpr k,h,k]
      · rcases Nat.lt_trichotomy c.val z.val with m | m | m
        · simp [Nat.compare_eq_eq.mpr h,Nat.compare_eq_eq.mpr k,Nat.compare_eq_lt.mpr m,h,k,m]
        · simp [Nat.compare_eq_eq.mpr h,Nat.compare_eq_eq.mpr k,Nat.compare_eq_eq.mpr m,h,k,m]
        · simp [Nat.compare_eq_eq.mpr h,Nat.compare_eq_eq.mpr k,Nat.compare_eq_gt.mpr m,h,k,show ¬ c.val < z.val by omega]
      · simp [Nat.compare_eq_eq.mpr h,Nat.compare_eq_gt.mpr k,h,show ¬ b.val < y.val by omega,show ¬ b.val = y.val by omega]
    · simp [Nat.compare_eq_gt.mpr h,show ¬ a.val < x.val by omega,show ¬ a.val = x.val by omega]
  · intro a b h; simp only [before,decide_eq_true_eq,decide_eq_false_iff_not] at *; omega
  · intro a b c h g; simp only [before,decide_eq_false_iff_not] at *; omega

/-- `enumerate` over a slice. -/
private theorem numbered {T : Type} (s : Slice T) (n : Nat) (k : Std.Usize) (left : s.val.length-k.val = n) :
    ∃ xs, (IteratorEnumerate (IteratorSliceIter T)).Yields ⟨⟨s,k.val⟩,k⟩ xs ∧ xs.length ≤ n ∧ xs.Pairwise (fun x y => x.1 ≠ y.1) ∧
      ∀ x, x ∈ xs ↔ k.val ≤ x.1.val ∧ s.val[x.1.val]? = some x.2 := by
  have max : s.val.length ≤ Std.Usize.max := s.property
  induction n generalizing k with
  | zero =>
    have past : ¬ k.val < s.val.length := by omega
    refine ⟨[],.nil (t := ⟨⟨s,k.val⟩,k⟩) ?_,Nat.le_refl _,.nil,fun x => ?_⟩
    · change core.iter.adapters.enumerate.IteratorEnumerate.next _ _ = _
      simp [core.iter.adapters.enumerate.IteratorEnumerate.next,core.slice.iter.IteratorSliceIter.next,past]
    · simp only [List.not_mem_nil,false_iff,not_and]
      intro le; rw [List.getElem?_eq_none (by omega)]; simp
  | succ n ih =>
    have inside : k.val < s.val.length := by omega
    obtain ⟨m,add,_,m_is⟩ := Straight.plusSize k 1#usize (by change k.val+1 ≤ _; omega)
    have m_is : m.val = k.val+1 := m_is
    obtain ⟨xs,yields,short,own,mem⟩ := ih m (by omega)
    refine ⟨(k,s.val[k.val]) :: xs,.cons (t := ⟨⟨s,m.val⟩,m⟩) ?_ yields,by simpa using short,
      List.pairwise_cons.mpr ⟨fun x hx e => ?_,own⟩,fun x => ?_⟩
    · change core.iter.adapters.enumerate.IteratorEnumerate.next _ _ = _
      simp [core.iter.adapters.enumerate.IteratorEnumerate.next,core.slice.iter.IteratorSliceIter.next,inside,add,m_is]
      rfl
    · have := ((mem x).mp hx).1
      dsimp only at e; rw [← e,m_is] at this; omega
    · rw [List.mem_cons,mem,m_is]
      constructor
      · rintro (rfl | ⟨le,at_⟩)
        · exact ⟨Nat.le_refl _,List.getElem?_eq_getElem inside⟩
        · exact ⟨by omega,at_⟩
      · rintro ⟨le,at_⟩
        by_cases e : x.1.val = k.val
        · left
          rw [e,List.getElem?_eq_getElem inside] at at_
          exact Prod.ext (UScalar.eq_of_val_eq e) (Option.some.inj at_).symm
        · exact .inr ⟨by omega,at_⟩

theorem ranges_is (o : bald_macho_input.MachoObject) : ∃ v, code_ranges o = ok v ∧ v.val.Pairwise (fun r s => r.1.val ≤ s.1.val) ∧
    v.val.Pairwise (fun r s => r.2.2 ≠ s.2.2) ∧
    ∀ r : Row, r ∈ v.val ↔ ∃ s, o.sections.val[r.2.2.val]? = some s ∧ code s = true ∧ row (r.2.2,s) = some r := by
  have same : (alloc.vec.Vec.deref o.sections).val = o.sections.val := by simp [alloc.vec.Vec.deref]
  obtain ⟨xs,yields,short,own,mem⟩ := numbered (alloc.vec.Vec.deref o.sections) _ 0#usize rfl
  have kept := yields.filter code_ranges.closure.Insts.CoreOpsFunctionFnMutTupleShared3PairUsizeShared2MachoSectionBool () (fun x => code x.2)
    fun x _ => by
      obtain ⟨i,s⟩ := x
      change Std.bind (bald_macho_input.MachoSection.is_code s) _ = _
      simp only [bald_macho_input.MachoSection.is_code,lift,bind_ok]; rfl
  have rows := kept.filterMap
    code_ranges.closure_1.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared2MachoSectionOptionTupleU64U64Usize () row fun x _ => by
      obtain ⟨i,s⟩ := x
      change code_ranges.closure_1.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared2MachoSectionOptionTupleU64U64Usize.call_mut () (i,s) = _
      unfold code_ranges.closure_1.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared2MachoSectionOptionTupleU64U64Usize.call_mut row
      cases e : U64.checked_add s.addr s.size <;> simp [e,lift]
  have few : ((xs.filter fun x => code x.2).filterMap row).length ≤ Std.Usize.max := by
    have : (alloc.vec.Vec.deref o.sections).val.length ≤ Std.Usize.max := (alloc.vec.Vec.deref o.sections).property
    exact (List.length_filterMap_le _ _).trans ((List.length_filter_le _ _).trans (by omega))
  obtain ⟨v,run,v_is⟩ := rows.collect few
  obtain ⟨t,sort,perm,sorted⟩ := Straight.result (core.slice.Slice.sort_unstable.spec _ v.slice before order)
  refine ⟨⟨t⟩,?_,?_,?_,fun r => ?_⟩
  · unfold code_ranges
    simp only [core.slice.Slice.iter,Iterator.enumerate.trait_default,Iterator.enumerate.default,Iterator.filter.default,Iterator.filter_map.default,bind_ok]
    rw [show (0#usize : Std.Usize).val = 0 from rfl] at run
    rw [run]
    simp only [bind_ok,lift,alloc.vec.Vec.deref_mut,uncurry,sort]
  · change t.val.Pairwise _
    refine sorted.imp fun {a b} h => ?_
    simp only [before,decide_eq_false_iff_not] at h; omega
  · change t.val.Pairwise _
    rw [perm.pairwise_iff fun h => Ne.symm h]
    change v.val.Pairwise _
    rw [v_is,List.pairwise_filterMap]
    refine (own.filter _).imp fun {a b} ne r hr s hs => ?_
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp hr
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp hs
    exact ne
  · change r ∈ t.val ↔ _
    rw [perm.mem_iff]
    change r ∈ v.val ↔ _
    rw [v_is,List.mem_filterMap]
    constructor
    · rintro ⟨x,m,is⟩
      obtain ⟨m,c⟩ := List.mem_filter.mp m
      obtain ⟨_,at_⟩ := (mem x).mp m
      obtain ⟨i,s⟩ := x
      have : r.2.2 = i := by
        obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp is
        rfl
      rw [same] at at_
      exact ⟨s,this ▸ at_,c,this ▸ is⟩
    · rintro ⟨s,at_,c,is⟩
      exact ⟨(r.2.2,s),List.mem_filter.mpr ⟨(mem _).mpr ⟨Nat.zero_le _,by rw [same]; exact at_⟩,c⟩,is⟩

#print axioms ranges_is
end MachoHintRanges
