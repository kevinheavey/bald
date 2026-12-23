import LayoutBinSframe

/-! The inputs of a merged SFrame table are the sections placed there which are not empty. -/
open Aeneas Aeneas.Std Result bald_layout_bin_sframe
open core.iter.traits.iterator
namespace SframeInputs

set_option linter.unusedSimpArgs false

abbrev Item := Std.Usize × bald_layout_placement.Placement

/-- Every tag above the three reserved ones is the complement of an output section. -/
def placed (output : Std.U32) (p : bald_layout_placement.Placement) : Bool := decide (2 < p.out_sec.val ∧ (~~~ (p.out_sec : Std.U32)) = output)

def Names (file : Std.Usize) (index : Std.Usize) (id : bald_input_types.InputSectionId) : Prop :=
  id.file.val = file.val ∧ id.section.val = index.val

theorem small (n : Std.Usize) (h : n.val ≤ Std.U32.max) : (n <= UScalar.cast .Usize core.num.U32.MAX) := by
  have : (UScalar.cast .Usize core.num.U32.MAX : Std.Usize).val = Std.U32.max := by
    simp [Std.U32.rMax,Std.U32.max,Std.U32.numBits]
  change n.val ≤ _
  omega

/-- For any sections with 32-bit indices, `tables` names those placed in `output` which are not empty, in order. The size is only
asked for a section placed there: `size` may fail for any other. -/
theorem tables_exact {I F : Type} (it : Iterator I Item) (fn : core.ops.function.Fn F Std.Usize Std.U64) (file : Std.Usize)
    (i : I) (rows : List Item) (yields : it.Yields i rows) (output : Std.U32) (f : F) (size : Std.Usize → Std.U64)
    (sized : ∀ r ∈ rows, placed output r.2 = true → fn.call f r.1 = ok (size r.1))
    (file32 : file.val ≤ Std.U32.max) (index32 : ∀ r ∈ rows, r.1.val ≤ Std.U32.max) :
    ∃ m ids, tables it fn file i output f = ok m ∧
      (IteratorMap (IteratorFilter (IteratorFilter it
        (tables.closure.Insts.CoreOpsFunctionFnMutTupleShared1PairUsizeShared0PlacementBool it fn))
        (tables.closure_1.Insts.CoreOpsFunctionFnMutTupleShared1PairUsizeShared0PlacementBool it fn))
        (tables.closure_2.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared0PlacementInputSectionId it fn)).Yields m ids ∧
      List.Forall₂ (Names file) ((rows.filter fun r => placed output r.2 && decide (size r.1 ≠ 0#u64)).map (·.1)) ids := by
  have one := yields.filter (tables.closure.Insts.CoreOpsFunctionFnMutTupleShared1PairUsizeShared0PlacementBool it fn) output
    (fun r => placed output r.2) (fun r _ => by
      obtain ⟨n,p⟩ := r
      have mark : (bald_layout_placement.PlacementTarget.MERGE : Std.U32).val = 2 := by simp [bald_layout_placement.PlacementTarget.MERGE]
      simp only [tables.closure.Insts.CoreOpsFunctionFnMutTupleShared1PairUsizeShared0PlacementBool.call_mut,uncurry,
        bald_layout_placement.PlacementTarget.output_section]
      by_cases above : 2 < p.out_sec.val
      · have h : p.out_sec > bald_layout_placement.PlacementTarget.MERGE := by change _ < p.out_sec.val; omega
        simp only [h,ite_true,lift,bald_layout_merge_types.OutputSectionId.from_u32,bind_ok,bind_tc_ok,core.option.PartialEqOption.eq,
          bald_layout_merge_types.OutputSectionId.Insts.CoreCmpPartialEqOutputSectionId.eq,placed,above,true_and]
      · have h : ¬ p.out_sec > bald_layout_placement.PlacementTarget.MERGE := by change ¬ _ < p.out_sec.val; omega
        simp only [h,ite_false,bind_ok,bind_tc_ok,core.option.PartialEqOption.eq,placed,above,false_and,decide_false])
  have two := one.filter (tables.closure_1.Insts.CoreOpsFunctionFnMutTupleShared1PairUsizeShared0PlacementBool it fn) f
    (fun r => decide (size r.1 ≠ 0#u64)) (fun r m => by
      obtain ⟨m,p⟩ := List.mem_filter.mp m
      have run := sized r m p
      obtain ⟨n,p⟩ := r
      simp only [tables.closure_1.Insts.CoreOpsFunctionFnMutTupleShared1PairUsizeShared0PlacementBool.call_mut,uncurry,run,bind_ok,bind_tc_ok]
      refine congrArg (fun b => ok (b,f)) ?_
      by_cases z : size n = 0#u64
      · simp [z]
      · simp [z])
  let ident : Item → bald_input_types.InputSectionId := fun r => ⟨UScalar.cast .U32 file,UScalar.cast .U32 r.1⟩
  have three := two.map (tables.closure_2.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared0PlacementInputSectionId it fn) file ident (fun r m => by
      have fits := index32 r (List.mem_filter.mp (List.mem_filter.mp m).1).1
      obtain ⟨n,p⟩ := r
      have h1 := small file file32
      have h2 := small n fits
      simp only [tables.closure_2.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared0PlacementInputSectionId.call_mut,uncurry,
        bald_input_types.InputSectionId.from_usize_unchecked,bald_input_types.FileId.from_usize_unchecked,
        bald_input_types.SectionId.from_usize_unchecked,bald_input_types.InputSectionId.new,lift,massert,h1,h2,ite_true,bind_ok,bind_tc_ok,ident])
  refine ⟨_,_,by simp [tables,Iterator.filter.default,Iterator.map.default],three,?_⟩
  rw [List.filter_filter,List.forall₂_map_left_iff,List.forall₂_map_right_iff]
  have same : (rows.filter fun r => decide (size r.1 ≠ 0#u64) && placed output r.2) = rows.filter fun r => placed output r.2 && decide (size r.1 ≠ 0#u64) := by
    congr 1; funext r; exact Bool.and_comm _ _
  rw [same]
  refine List.forall₂_same.mpr fun r m => ?_
  have fits := index32 r (List.mem_filter.mp m).1
  constructor
  · simp only [ident]; exact UScalar.cast_val_mod_pow_of_inBounds_eq .U32 file (by scalar_tac)
  · simp only [ident]; exact UScalar.cast_val_mod_pow_of_inBounds_eq .U32 r.1 (by scalar_tac)

#print axioms tables_exact

end SframeInputs
