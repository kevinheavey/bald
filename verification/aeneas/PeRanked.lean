import PeNameSort
import SliceParts

/-! An order file and the call graph rank only the sections of one output section and name among each other:
no section moves past one of another name, so tables that are spread over names stay as they are. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_section_order bald_par PartialLoop SliceParts
namespace PeRanked
open PeNameSort (Row)
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

variable (names : bald_pe_write_types.InputSectionRef → List Std.U8) (ranks : bald_pe_write_types.InputSectionRef → Nat)

/-- What the sections of one run share. -/
def shared (x : Row) : Nat × List Std.U8 := (x.2.1.val,names x.1)

def byRank : Row → Row → Ordering := compareOn fun x => ranks x.1

instance : Std.TransCmp (byRank ranks) := by unfold byRank; infer_instance

/-- `after` is `before` where the sections of each run were sorted by their ranks, and equal ranks keep their order. -/
def Ranked (before after : List Row) : Prop := ∃ runs : List (List Row), before = runs.flatten ∧
  after = (runs.map (StableLists.sorted (byRank ranks))).flatten ∧ ∀ run ∈ runs, ∀ x ∈ run, ∀ y ∈ run, shared names x = shared names y

variable {names ranks}

theorem Ranked.perm {b a : List Row} (h : Ranked names ranks b a) : a.Perm b := by
  obtain ⟨runs,rfl,rfl,one⟩ := h
  induction runs with
  | nil => exact .nil
  | cons r rs ih =>
    simp only [List.map_cons,List.flatten_cons]
    exact (StableLists.perm r).append (ih fun q m => one q (List.mem_cons_of_mem _ m))

/-- **The output sections and names stay where they are.** -/
theorem Ranked.shared_same {b a : List Row} (h : Ranked names ranks b a) : a.map (shared names) = b.map (shared names) := by
  obtain ⟨runs,rfl,rfl,one⟩ := h
  induction runs with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons,List.flatten_cons,List.map_append]
    rw [ih fun q m => one q (List.mem_cons_of_mem _ m)]
    congr 1
    have here := one r List.mem_cons_self
    have p := StableLists.perm (cmp := byRank ranks) r
    cases r with
    | nil => simp [List.perm_nil.mp p]
    | cons x xs =>
      have all : ∀ l : List Row, (∀ y ∈ l, y ∈ x :: xs) → l.map (shared names) = List.replicate l.length (shared names x) := fun l m => by
        rw [List.eq_replicate_iff]
        refine ⟨List.length_map _,fun k mk => ?_⟩
        obtain ⟨y,my,rfl⟩ := List.mem_map.mp mk
        exact here y (m y my) x List.mem_cons_self
      rw [all _ fun y m => p.mem_iff.mp m,all _ fun _ m => m,p.length_eq]

/-- **Sections that no list names stay as they are,** if those with one name have equal ranks. -/
theorem Ranked.same {b a : List Row} (h : Ranked names ranks b a) (level : ∀ x ∈ b, ∀ y ∈ b, shared names x = shared names y → ranks x.1 = ranks y.1) : a = b := by
  obtain ⟨runs,rfl,rfl,one⟩ := h
  congr 1
  refine (List.map_congr_left fun r m => ?_).trans (List.map_id _)
  refine StableLists.sorted_same (List.pairwise_of_forall_mem_list fun x mx y my => ?_)
  have := level x (List.mem_flatten_of_mem m mx) y (List.mem_flatten_of_mem m my) (one r m x mx y my)
  simp [byRank,compareOn,this]

section run
variable {T1 T2 : Type} {nameOf : core.ops.function.Fn T1 bald_pe_write_types.InputSectionRef (Slice Std.U8)}
  {rankOf : core.ops.function.Fn T2 bald_pe_write_types.InputSectionRef Std.Usize} {n : T1} {r : T2}
  {name' : bald_pe_write_types.InputSectionRef → Slice Std.U8} {rank' : bald_pe_write_types.InputSectionRef → Std.Usize}

/-- Where a run ends. -/
private theorem end_ok (pn : ∀ i, nameOf.call n i = ok (name' i)) (c : Slice Row) (a : Nat) (first : Row) (e : Std.Usize) (ae : a < e.val) (ec : e.val ≤ c.val.length)
    (one : ∀ k (h : k < c.val.length), a ≤ k → k < e.val → shared (fun i => (name' i).val) c.val[k] = shared (fun i => (name' i).val) first) :
    Gives (rank_within_names_loop0_loop0 nameOf c n first.2.1 (name' first.1) e) fun f => a < f.val ∧ f.val ≤ c.val.length ∧
      ∀ k (h : k < c.val.length), a ≤ k → k < f.val → shared (fun i => (name' i).val) c.val[k] = shared (fun i => (name' i).val) first := by
  unfold rank_within_names_loop0_loop0
  refine Gives.loops (fun e => a < e.val ∧ e.val ≤ c.val.length ∧
      ∀ k (h : k < c.val.length), a ≤ k → k < e.val → shared (fun i => (name' i).val) c.val[k] = shared (fun i => (name' i).val) first) ?_ ⟨ae,ec,one⟩
  rintro e ⟨ae,ec,one⟩
  unfold rank_within_names_loop0_loop0.body
  dsimp only
  split
  · rename_i lt
    have lt : e.val < c.val.length := by simpa [Slice.len_val] using lt
    refine Gives.step fun x gx => ?_
    have is := got_slice x gx
    obtain ⟨xi,xo,xk⟩ := x
    rw [List.getElem?_eq_getElem lt,Option.some.injEq] at is
    refine Gives.step fun b bv => ?_
    split
    · rename_i yes
      rw [pn]
      simp only [bind_ok,core.slice.cmp.PartialEqSlice.eq_u8]
      split
      · rename_i text
        refine Gives.step fun g run => Gives.ret ?_
        have room := c.property
        obtain ⟨z,add,add',zv⟩ := Straight.plusSize e 1#usize (by simp; omega)
        have gz : g = z := by first | exact ok_same (run.symm.trans add) | exact (ok_same run).symm.trans add'
        subst gz
        have zv : g.val = e.val + 1 := by simpa using zv
        refine ⟨by omega,by omega,fun k h ak kg => ?_⟩
        by_cases last : k = e.val
        · subst last
          rw [is]
          have out : xo = first.2.1 := by
            have := ok_same bv
            simp_all
          have text : (name' xi).val = (name' first.1).val := List.map_injective_iff.mpr (fun _ _ e => UScalar.val_eq_imp _ _ e) (by simpa using text)
          simp [shared,out,text]
        · exact one k h ak (by omega)
      · exact Gives.ret ⟨ae,ec,one⟩
    · exact Gives.ret ⟨ae,ec,one⟩
  · exact Gives.ret ⟨ae,ec,one⟩

/-- **Only sections of one output section and name change places, by their ranks.** -/
theorem ranked_ok (pn : ∀ i, nameOf.call n i = ok (name' i)) (pr : ∀ i, rankOf.call r i = ok (rank' i)) (c : Slice Row) :
    Gives (rank_within_names nameOf rankOf c n r) fun out => Ranked (fun i => (name' i).val) (fun i => (rank' i).val) c.val out.val := by
  unfold rank_within_names rank_within_names_loop0
  let R := StableLists.sorted (byRank fun i => (rank' i).val)
  refine Gives.loops (fun (d,start) => ∃ runs : List (List Row), c.val.take start.val = runs.flatten ∧ start.val ≤ c.val.length ∧
      d.val = (runs.map R).flatten ++ c.val.drop start.val ∧
      ∀ run ∈ runs, ∀ x ∈ run, ∀ y ∈ run, shared (fun i => (name' i).val) x = shared (fun i => (name' i).val) y) ?_
    ⟨[],by simp,by simp,by simp,by simp⟩
  rintro ⟨d,start⟩ ⟨runs,taken,sc,dv,one⟩
  have front : ((runs.map R).flatten).length = start.val := by
    have p : ((runs.map R).flatten).Perm (c.val.take start.val) := Ranked.perm ⟨runs,taken,rfl,one⟩
    rw [p.length_eq,List.length_take]; omega
  have long : d.val.length = c.val.length := by rw [dv,List.length_append,front,List.length_drop]; omega
  have there (k : Nat) (h : k < d.val.length) (sk : start.val ≤ k) : d.val[k] = c.val[k] := by
    have : d.val[k]? = c.val[k]? := by
      rw [dv,List.getElem?_append_right (by omega),front,List.getElem?_drop]
      congr 1; omega
    rwa [List.getElem?_eq_getElem h,List.getElem?_eq_getElem (by omega),Option.some.injEq] at this
  unfold rank_within_names_loop0.body
  dsimp only
  split
  · rename_i lt
    have lt : start.val < d.val.length := by simpa [Slice.len_val] using lt
    refine Gives.step fun x gx => ?_
    have is := got_slice x gx
    rw [List.getElem?_eq_getElem lt,Option.some.injEq] at is
    obtain ⟨xi,xo,xk⟩ := x
    refine Gives.step fun sh run => ?_
    obtain rfl : name' xi = sh := ok_same ((pn xi).symm.trans run)
    refine Gives.step fun e run => ?_
    have room := d.property
    obtain ⟨z,add,add',zv⟩ := Straight.plusSize start 1#usize (by simp; omega)
    have ez : e = z := by first | exact ok_same (run.symm.trans add) | exact (ok_same run).symm.trans add'
    subst ez
    have zv : e.val = start.val + 1 := by simpa using zv
    refine Gives.step fun f run => ?_
    obtain ⟨sf,fd,same⟩ := end_ok pn d start.val (xi,xo,xk) e (by omega) (by omega) (fun k h sk ke => by
      obtain rfl : k = start.val := by omega
      rw [is]) f run
    refine Gives.step fun ⟨s,back⟩ cut => ?_
    simp only [core.slice.index.Slice.index_mut,core.slice.index.SliceIndexRangeUsizeSlice.index_mut] at cut
    rw [ite_eq_left ⟨by scalar_tac,by scalar_tac⟩] at cut
    obtain ⟨sv,bv⟩ := Prod.mk.inj (ok_same cut)
    have sv : s.val = (c.val.drop start.val).take (f.val-start.val) := by
      rw [← sv]
      apply List.ext_getElem?
      intro k
      simp only [Slice.from_val,List.slice,List.getElem?_take,List.getElem?_drop]
      split
      · rw [List.getElem?_eq_getElem (by omega),List.getElem?_eq_getElem (by omega),there _ (by omega) (by omega)]
      · rfl
    obtain ⟨t,sorts,tv⟩ := StableLists.stable_ok (cmp := byRank fun i => (rank' i).val) (s := s)
      (c := fun a b => do
        let (x,_) ← rank_within_names.closure.Insts.CoreOpsFunctionFnMutTupleShared2TupleInputSectionRefOutputSectionIdU64Usize.call_mut nameOf rankOf r a
        let (y,_) ← rank_within_names.closure.Insts.CoreOpsFunctionFnMutTupleShared2TupleInputSectionRefOutputSectionIdU64Usize.call_mut nameOf rankOf r b
        core.cmp.OrdUsize.cmp x y) (fun ⟨_,_,_⟩ _ ⟨_,_,_⟩ _ => by
          simp [rank_within_names.closure.Insts.CoreOpsFunctionFnMutTupleShared2TupleInputSectionRefOutputSectionIdU64Usize.call_mut,pr,byRank,compareOn])
    refine Gives.step fun u run => ?_
    obtain rfl : u = t := ok_same (run.symm.trans sorts)
    refine Gives.ret ?_
    have ul : u.val.length = f.val-start.val := by
      rw [tv,(StableLists.perm _).length_eq,sv,List.length_take,List.length_drop]; omega
    refine ⟨runs ++ [s.val],?_,(show f.val ≤ _ by omega),?_,?_⟩
    · rw [List.flatten_append,← taken,sv,List.flatten_singleton]
      conv_lhs => rw [show f.val = start.val + (f.val-start.val) by omega]
      exact List.take_add
    · rw [← bv,List.map_append,List.flatten_append,Slice.from_val]
      simp only [List.setSlice!,List.map_singleton,List.flatten_singleton]
      rw [show min u.val.length (d.val.length-start.val) = u.val.length by omega,List.take_length,
        show start.val+u.val.length = f.val by omega]
      congr 1
      · congr 1
        rw [dv]; exact List.take_left' front
      · apply List.ext_getElem?
        intro k
        rw [List.getElem?_drop,List.getElem?_drop]
        by_cases h : f.val + k < d.val.length
        · rw [List.getElem?_eq_getElem h,List.getElem?_eq_getElem (by omega),there _ h (by omega)]
        · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]
    · intro q mq
      rcases List.mem_append.mp mq with m | m
      · exact one q m
      · obtain rfl := List.mem_singleton.mp m
        have : ∀ x ∈ s.val, shared (fun i => (name' i).val) x = shared (fun i => (name' i).val) (xi,xo,xk) := fun x mx => by
          rw [sv] at mx
          obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem mx
          have hk' := hk
          rw [List.length_take,List.length_drop] at hk'
          rw [List.getElem_take,List.getElem_drop,← there _ (by omega) (by omega)]
          exact same _ (by omega) (by omega) (by omega)
        exact fun x mx y my => (this x mx).trans (this y my).symm
  · rename_i ge
    have ge : ¬ start.val < d.val.length := by simpa [Slice.len_val] using ge
    refine Gives.ret ⟨runs,?_,?_,one⟩
    · rw [← taken,List.take_of_length_le (by omega)]
    · rw [dv,List.drop_eq_nil_of_le (by omega),List.append_nil]

end run

#print axioms Ranked.perm
#print axioms Ranked.shared_same
#print axioms Ranked.same
#print axioms ranked_ok
end PeRanked
