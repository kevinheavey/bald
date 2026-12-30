import MachoTargets
import LoopRounds

/-! Whether two places of an object are in the same atom, which an assembler needs to know for `.`. -/
open Aeneas Aeneas.Std Result bald_macho_reloc bald_macho_reloc_target
namespace MachoAtomStarts
open MachoTargets (Object Entry type at_vec at_slice)
set_option linter.unusedSimpArgs false

/-- The symbol starts an atom: it is in a section, not for debuggers, and has no N_ALT_ENTRY. -/
def Starts (y : Entry) : Prop := type y = 7 ∧ y.n_type.val < 32 ∧ y.n_desc.val/2^9 % 2 = 0

instance (y : Entry) : Decidable (Starts y) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

private theorem same {t} (x y : UScalar t) : x = y ↔ x.bv = y.bv := by cases x; cases y; simp

private theorem stab_is (y : Entry) : ∃ b, bald_macho_types.Nlist64.is_stab y = ok b ∧ (b = true ↔ ¬y.n_type.val < 32) := by
  refine ⟨_,by simp only [bald_macho_types.Nlist64.is_stab,lift,bind_ok]; rfl,?_⟩
  rw [bne_iff_ne,ne_eq,same,bald_macho_types.N_STAB]
  have : ∀ b : BitVec 8, b &&& 224#8 = 0#8 ↔ b.toNat < 32 := by decide
  exact not_congr (this y.n_type.bv)

private theorem alt_is (y : Entry) : (y.n_desc &&& bald_macho_types.N_ALT_ENTRY) = 0#u16 ↔ y.n_desc.val/2^9 % 2 = 0 := by
  rw [same,bald_macho_types.N_ALT_ENTRY]
  change y.n_desc.bv &&& BitVec.twoPow 16 9 = 0#16 ↔ y.n_desc.bv.toNat/2^9 % 2 = 0
  have := MachoTargets.flag y.n_desc.bv 9
  rw [← not_iff_not,← ne_eq,this]
  simp [BitVec.getLsbD,Nat.testBit_eq_decide_div_mod_eq]

/-- One symbol after another. -/
private theorem walk (s : Slice Entry) : ∀ (rest : List Entry) (i : Nat) (v : alloc.vec.Vec Std.U64), s.val.drop i = rest → v.val.length ≤ i →
    ∃ v', atom_starts_loop ⟨s,i⟩ v = ok v' ∧ v'.val = v.val ++ (rest.filter fun y => decide (Starts y)).map (·.n_value) := by
  intro rest
  induction rest with
  | nil =>
    intro i v at_ _
    refine ⟨v,?_,by simp⟩
    unfold atom_starts_loop
    exact LoopRounds.last (by simp only [atom_starts_loop.body,LoopRounds.noItem s i at_,bind_ok,uncurry])
  | cons y rest ih =>
    intro i v at_ short
    obtain ⟨next,rest_,_⟩ := LoopRounds.item s i y rest at_
    have inside : i < s.val.length := by
      by_contra out; rw [List.drop_eq_nil_of_le (by omega)] at at_; cases at_
    obtain ⟨b,defined,hb⟩ := MachoTargets.defined_is y
    obtain ⟨c,stab,hc⟩ := stab_is y
    by_cases starts : Starts y
    · have : b = true := hb.mpr starts.1
      subst this
      have : c = false := by simpa using fun h => hc.mp h starts.2.1
      subst this
      obtain ⟨w,push,vw⟩ : ∃ w, alloc.vec.Vec.push v y.n_value = ok w ∧ w.val = v.val ++ [y.n_value] :=
        Straight.result (alloc.vec.Vec.push_spec v y.n_value (by have := s.property; omega))
      obtain ⟨v',run,is⟩ := ih (i+1) w rest_ (by rw [vw]; simp; omega)
      refine ⟨v',?_,by rw [is,vw]; simp [starts]⟩
      unfold atom_starts_loop at run ⊢
      refine (LoopRounds.more ?_).trans run
      simp only [atom_starts_loop.body,next,bind_ok,uncurry,defined,stab,Bool.false_eq_true,ite_true,ite_false,lift,(alt_is y).mpr starts.2.2,push]
    · obtain ⟨v',run,is⟩ := ih (i+1) v rest_ (by omega)
      refine ⟨v',?_,by rw [is]; simp [starts]⟩
      unfold atom_starts_loop at run ⊢
      refine (LoopRounds.more ?_).trans run
      simp only [atom_starts_loop.body,next,bind_ok,uncurry,defined,stab,lift]
      cases b with
      | false => simp
      | true =>
        cases c with
        | true => simp
        | false =>
          have : ¬(y.n_desc &&& bald_macho_types.N_ALT_ENTRY) = 0#u16 := fun h =>
            starts ⟨hb.mp rfl,by by_contra big; exact absurd (hc.mpr big) nofun,(alt_is y).mp h⟩
          simp [this]

/-- The addresses where atoms start, in order. -/
theorem starts_are (x : Object) : ∃ v, atom_starts x = ok v ∧ v.val.Pairwise (fun a b => a.val ≤ b.val) ∧
    ∀ a, a ∈ v.val ↔ ∃ y ∈ x.symbols.val, Starts y ∧ y.n_value = a := by
  have all : (alloc.vec.Vec.deref x.symbols).val = x.symbols.val := by simp [alloc.vec.Vec.deref]
  obtain ⟨v,run,is⟩ := walk (alloc.vec.Vec.deref x.symbols) x.symbols.val 0 (alloc.vec.Vec.new Std.U64) (by rw [List.drop_zero,all]) (by simp)
  obtain ⟨w,sorted,perm,order⟩ := Straight.result (core.slice.Slice.sort_unstable_u64.spec v.slice)
  refine ⟨⟨w⟩,?_,order,fun a => ?_⟩
  · have first : alloc.vec.IntoIteratorSharedVec.into_iter x.symbols = ok ⟨alloc.vec.Vec.deref x.symbols,0⟩ := rfl
    simp only [atom_starts,first,bind_ok,run,lift,alloc.vec.Vec.deref_mut,uncurry,sorted]
  · change a ∈ w.val ↔ _
    rw [perm.mem_iff,show v.slice.val = v.val from rfl,is]
    simp [and_assoc]

/-- **Whether two addresses are in one atom.** No other atom starts after the first, up to the second. -/
theorem atom_is {index : SectionIndex} {o : bald_macho_ids.ObjectId} {x : Object} (object : index.objects.val[o.val]? = some x)
    (tables : index.starts.val.length = index.objects.val.length) (start place : Std.U64) :
    ∃ b, SectionIndex.same_atom index o start place = ok b ∧ (b = true ↔ x.flags.val/2^13 % 2 = 0 ∨
      ∀ y ∈ x.symbols.val, Starts y → ¬(start.val < y.n_value.val ∧ y.n_value.val ≤ place.val)) := by
  have flag : (x.flags &&& bald_macho_types.MH_SUBSECTIONS_VIA_SYMBOLS) = 0#u32 ↔ x.flags.val/2^13 % 2 = 0 := by
    rw [same,bald_macho_types.MH_SUBSECTIONS_VIA_SYMBOLS]
    change x.flags.bv &&& BitVec.twoPow 32 13 = 0#32 ↔ x.flags.bv.toNat/2^13 % 2 = 0
    have := MachoTargets.flag x.flags.bv 13
    rw [← not_iff_not,← ne_eq,this]
    simp [BitVec.getLsbD,Nat.testBit_eq_decide_div_mod_eq]
  obtain ⟨u,cell⟩ : ∃ u, index.starts.val[o.val]? = some u := ⟨_,List.getElem?_eq_getElem (by
    rw [tables]; exact (List.getElem?_eq_some_iff.mp object).1)⟩
  rw [← MachoTargets.wide] at object cell
  unfold SectionIndex.same_atom
  simp only [bald_macho_ids.ObjectId.index,bind_ok,at_slice object,lift]
  by_cases whole : (x.flags &&& bald_macho_types.MH_SUBSECTIONS_VIA_SYMBOLS) = 0#u32
  · exact ⟨true,by simp only [whole,ite_true],by simp only [true_iff]; exact .inl (flag.mp whole)⟩
  obtain ⟨v,run,order,mem⟩ := starts_are x
  simp only [whole,ite_false,alloc.rcs.arc.Arc.Insts.CoreOpsDerefDeref.deref,bind_ok,at_vec cell,bald_par.Once.get_or_init,
    SectionIndex.same_atom.closure.Insts.CoreOpsFunctionFnOnceTupleVecU64.call_once,run]
  have all : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]
  -- Where the addresses after `start` begin.
  let k := v.val.findIdx fun a => decide (start.val < a.val)
  have split (i : Nat) (hi : i < v.val.length) : v.val[i].val ≤ start.val ↔ i < k := by
    constructor
    · intro le
      by_contra past
      have found : k < v.val.length := by omega
      have first := List.findIdx_getElem (w := found)
      simp only [decide_eq_true_eq] at first
      change start.val < (v.val[k]'found).val at first
      rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt past) with same | later
      · have e : v.val[k]'found = v.val[i] := getElem_congr_idx same
        rw [e] at first; omega
      · have := List.pairwise_iff_getElem.mp order _ i found hi later
        omega
    · intro lt
      simpa using List.not_of_lt_findIdx lt
  obtain ⟨c,search,vc⟩ := Straight.result (core.slice.Slice.partition_point.spec
    SectionIndex.same_atom.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2U64Bool (alloc.vec.Vec.deref v) start k
    (by rw [all]; exact List.findIdx_le_length) fun i hi => by
      have hi' : i < v.val.length := by rw [← all]; exact hi
      have at_ : (alloc.vec.Vec.deref v).val[i] = v.val[i] := by simp only [all]
      have asked : SectionIndex.same_atom.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2U64Bool.call_mut start v.val[i] =
        ok (decide (v.val[i].val ≤ start.val),start) := rfl
      rw [at_]
      exact asked.trans (by rw [decide_eq_decide.mpr (split i hi')]))
  have got : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U64) (alloc.vec.Vec.deref v) c = ok v.val[k]? := by
    simp only [core.slice.Slice.get,core.slice.index.Usize.get,Slice.getElem?_Usize_eq,all,vc]
  simp only [search,bind_ok,got,mt flag.mpr whole,false_or]
  have others : (∀ y ∈ x.symbols.val, Starts y → ¬(start.val < y.n_value.val ∧ y.n_value.val ≤ place.val)) ↔ ∀ a ∈ v.val, start.val < a.val → place.val < a.val := by
    constructor
    · intro h a a_in lt
      obtain ⟨y,y_in,starts,rfl⟩ := (mem a).mp a_in
      have := h y y_in starts; omega
    · intro h y y_in starts both
      have := h y.n_value ((mem _).mpr ⟨y,y_in,starts,rfl⟩) both.1; omega
  rw [others]
  cases next : v.val[k]? with
  | none =>
    refine ⟨true,rfl,by
      simp only [true_iff]
      intro a a_in lt
      obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp a_in
      have := (split i hi).mpr (by have := List.getElem?_eq_none_iff.mp next; omega)
      omega⟩
  | some n =>
    obtain ⟨k_in,rfl⟩ := List.getElem?_eq_some_iff.mp next
    refine ⟨decide (place.val < v.val[k].val),by
      simp only [core.option.Option.is_none_or,SectionIndex.same_atom.closure_2.Insts.CoreOpsFunctionFnOnceTupleShared1U64Bool.call_once,gt_iff_lt,UScalar.lt_equiv],?_⟩
    rw [decide_eq_true_iff]
    constructor
    · intro far a a_in lt
      obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp a_in
      have : ¬i < k := fun h => by have := (split i hi).mpr h; omega
      rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt this) with same | later
      · simp only [← same]; exact far
      · have := List.pairwise_iff_getElem.mp order _ i k_in hi later
        omega
    · intro h
      exact h _ (List.getElem_mem k_in) (by have := mt (split k k_in).mp (Nat.lt_irrefl k); omega)

#print axioms starts_are
#print axioms atom_is

end MachoAtomStarts
