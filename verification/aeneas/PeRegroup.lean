import PeSectionPlacement
import StableBlocks
import SliceParts
import LoopRounds
import RunsCollected

/-! A merged output section has what was its own first, then the sections that went there, each whole. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_section_placement bald_par PartialLoop SliceParts
open core.iter.traits.iterator (Iterator)
namespace PeRegroup

/-- A section in the output's order: its input section, its output section and its key. -/
abbrev Row := bald_pe_write_types.InputSectionRef × bald_pe_write_types.OutputSectionId × Std.U64
/-- A part of an output section, and what sorts it: where it goes, and its place among those that go there. -/
abbrev Piece := (bald_pe_write_types.OutputSectionId × Std.U32) × Slice Row

def pairs (x y : bald_pe_write_types.OutputSectionId × Std.U32) : Ordering := compareLex (compareOn (·.1.val)) (compareOn (·.2.val)) x y
instance : Std.TransCmp pairs := by unfold pairs; infer_instance

/-- Where an output section goes, and its place there: what is there already comes first. -/
def target (moved : List bald_pe_write_types.OutputSectionId) (ranks : List Std.U32) (out : bald_pe_write_types.OutputSectionId) : bald_pe_write_types.OutputSectionId × Std.U32 :=
  let place := moved.getD out.val out
  (place,if place = out then 0#u32 else Std.U32.wrapping_add 1#u32 (ranks.getD out.val 0#u32))

/-- The pieces of one output section. -/
theorem pieces_ok (it : core.slice.iter.Chunks Row) (pieces : alloc.vec.Vec Piece) (out : bald_pe_write_types.OutputSectionId) (i : Std.U32) :
    Gives (merge.regroup_loop0_loop0 it pieces out i) fun r => ∃ new : List Piece, r.val = pieces.val ++ new ∧ new.flatMap (·.2.val) = it.rest.val ∧ ∀ p ∈ new, p.1 = (out,i) := by
  unfold merge.regroup_loop0_loop0
  refine Gives.loops (fun (x : core.slice.iter.Chunks Row × alloc.vec.Vec Piece) => ∃ new : List Piece, x.2.val = pieces.val ++ new ∧ new.flatMap (·.2.val) ++ x.1.rest.val = it.rest.val ∧ ∀ p ∈ new, p.1 = (out,i)) ?_
    ⟨[],by simp,by simp,by simp⟩
  rintro ⟨now,ps⟩ ⟨new,is,flat,all⟩
  dsimp only at is flat ⊢
  unfold merge.regroup_loop0_loop0.body
  refine Gives.step fun ⟨o,it1⟩ h => ?_
  by_cases more : now.rest.val = []
  · obtain ⟨x,run,xv⟩ := Straight.result (core.slice.iter.IteratorChunks.next.exhausted now more)
    obtain rfl := ok_same (h.symm.trans run)
    cases xv
    exact Gives.ret ⟨new,is,by simpa [more] using flat,all⟩
  · obtain ⟨x,run,s,xs,_,_,_,whole,_⟩ := Straight.result (core.slice.iter.IteratorChunks.next.spec now more)
    obtain rfl := ok_same (h.symm.trans run)
    dsimp only at xs whole
    subst xs
    refine Gives.step fun ps1 h1 => Gives.ret ⟨new ++ [((out,i),s)],?_,?_,fun p m => ?_⟩
    · dsimp only; rw [pushed _ h1,is,List.append_assoc]
    · dsimp only
      rw [List.flatMap_append,List.append_assoc,← flat,← whole]
      simp
    · rcases List.mem_append.mp m with m | m
      · exact all p m
      · rw [List.mem_singleton.mp m]

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- All pieces, before they are sorted. -/
theorem cut_ok (rows : Slice Row) (moved : Slice bald_pe_write_types.OutputSectionId) (ranks : Slice Std.U32) (p0 : alloc.vec.Vec Piece) (none_ : p0.val = [])
    (grouped : rows.val.Pairwise fun a b => a.2.1.val ≤ b.2.1.val) :
    Gives (merge.regroup_loop0 rows moved ranks p0) fun r => r.val.flatMap (·.2.val) = rows.val ∧ ∀ p ∈ r.val, ∀ a ∈ p.2.val, target moved.val ranks.val a.2.1 = p.1 := by
  unfold merge.regroup_loop0
  refine Gives.loops (fun (x : Slice Row × alloc.vec.Vec Piece) => x.2.val.flatMap (·.2.val) ++ x.1.val = rows.val ∧ ∀ p ∈ x.2.val, ∀ a ∈ p.2.val, target moved.val ranks.val a.2.1 = p.1) ?_
    ⟨by simp [none_],by simp [none_]⟩
  rintro ⟨rest,ps⟩ ⟨flat,all⟩
  dsimp only at flat all ⊢
  unfold merge.regroup_loop0.body
  refine Gives.step fun o h => ?_
  obtain rfl := ok_same (show ok rest.val.head? = ok o from h)
  cases e : rest.val with
  | nil => exact Gives.ret ⟨by simpa [e] using flat,all⟩
  | cons first more =>
    obtain ⟨input,out,key⟩ := first
    simp only [List.head?_cons]
    have order_ : rest.val.Pairwise fun a b : Row => a.2.1.val ≤ b.2.1.val := grouped.sublist (by rw [← flat]; exact List.sublist_append_right _ _)
    let P : Row → Bool := fun a => decide (a.2.1 = out)
    have pass := first_ones P rest.val (by
      rw [e] at order_ ⊢
      refine List.pairwise_iff_getElem.mpr fun i j hi hj ij pb => ?_
      have all_ := List.pairwise_iff_getElem.mp order_
      have pb : ((input,out,key) :: more)[j].2.1 = out := by simpa [P] using pb
      have low : out.val ≤ ((input,out,key) :: more)[i].2.1.val := by
        rcases Nat.eq_zero_or_pos i with rfl | pos
        · exact Nat.le_refl _
        · exact all_ 0 i (by simp) hi pos
      have up := all_ i j hi hj ij
      rw [pb] at up
      simp only [P,decide_eq_true_eq]
      exact UScalar.eq_of_val_eq (Nat.le_antisymm up low))
    refine Gives.step fun n h1 => ?_
    have nv : n.val = rest.val.countP P := by
      refine part_ok List.countP_le_length (fun i h => ?_) n h1
      rw [← pass i h]
      change (do let b ← (ok (decide (rest.val[i].2.1 = out)) : Result Bool); ok (b,out)) = _
      exact bind_tc_ok _ _
    refine Gives.step fun ⟨section_,behind⟩ h2 => ?_
    have parts : section_.val = rest.val.take n.val ∧ behind.val = rest.val.drop n.val := by
      unfold core.slice.Slice.split_at at h2
      split at h2
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ok_same h2)
        simp
      · simp at h2
    refine Gives.step fun i1 h3 => Gives.step fun place h4 => Gives.step fun b h5 => Gives.step fun i2 h6 => Gives.step fun w h7 => Gives.step fun it h8 => Gives.step fun ps1 h9 => Gives.ret ?_
    obtain ⟨new,is,flat1,keys⟩ := pieces_ok it ps place i2 ps1 h9
    have goes : target moved.val ranks.val out = (place,i2) := by
      obtain rfl := ok_same (show ok (UScalar.cast .Usize out) = ok i1 from h3)
      have at_ : moved.val[out.val]? = some place := by have := got_slice place h4; simpa using this
      obtain rfl := ok_same (show ok (decide (place = out)) = ok b from h5)
      unfold target
      rw [List.getD_eq_getElem?_getD,at_]
      by_cases own : place = out
      · rw [decide_eq_true own,ite_eq_left rfl] at h6
        obtain rfl := ok_same h6
        simp [own]
      · rw [decide_eq_false own,ite_eq_right (by simp)] at h6
        obtain ⟨r,h10,h11⟩ := bound h6
        have rank : ranks.val[out.val]? = some r := by have := got_slice r h10; simpa using this
        have sum : i2 = Std.U32.wrapping_add 1#u32 r := by
          first
            | exact (ok_same (show ok (Std.U32.wrapping_add 1#u32 r) = ok i2 from h11)).symm
            | (have := UScalar.add_equiv 1#u32 r
               rw [show (1#u32 : Std.U32) + r = ok i2 from h11] at this
               refine UScalar.eq_of_val_eq ?_
               rw [Std.U32.wrapping_add_val_eq,this.2.1]
               exact (Nat.mod_eq_of_lt (by have := this.1; scalar_tac)).symm)
        simp [own,rank,sum]
    have cut : it.rest.val = section_.val := by
      unfold core.slice.Slice.chunks at h8
      split at h8
      · obtain rfl := ok_same h8; rfl
      · simp at h8
    refine ⟨?_,fun p m a ma => ?_⟩
    · dsimp only
      rw [is,List.flatMap_append,flat1,cut,parts.1,parts.2,List.append_assoc,List.take_append_drop]; exact flat
    · dsimp only at m
      rw [is] at m
      rcases List.mem_append.mp m with m | m
      · exact all p m a ma
      · have inside : a ∈ rest.val.take n.val := by
          rw [← parts.1,← cut,← flat1]; exact List.mem_flatMap.mpr ⟨p,m,ma⟩
        obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp inside
        have hi' : i < n.val ∧ i < rest.val.length := by simpa using hi
        have := pass i hi'.2
        rw [← nv,decide_eq_true hi'.1] at this
        rw [keys p m,← goes,List.getElem_take,show rest.val[i].2.1 = out by simpa [P] using this]

private theorem pairs_ok (x y : bald_pe_write_types.OutputSectionId × Std.U32) :
    (Pair.Insts.CoreCmpOrd bald_pe_write_types.OutputSectionId.Insts.CoreCmpOrd core.cmp.OrdU32).cmp x y = ok (pairs x y) := by
  obtain ⟨a,b⟩ := x
  obtain ⟨c,d⟩ := y
  change (do let o ← ok (compare a.val c.val); match o with | .eq => ok (compare b.val d.val) | o => ok o) = _
  simp only [bind_tc_ok,pairs,compareLex,compareOn]
  cases compare a.val c.val <;> rfl

/-- **Merged sections stay whole.** The result is what a stable sort by where each output section goes gives, so those of one section keep their order and nothing gets in between. -/
theorem regroup_ok (par : Par) (rows : Slice Row) (moved : Slice bald_pe_write_types.OutputSectionId) (ranks : Slice Std.U32) (grouped : rows.val.Pairwise fun a b => a.2.1.val ≤ b.2.1.val) :
    Gives (merge.regroup par rows moved ranks) fun r =>
      r.val = (StableLists.sorted (fun a b : Row => pairs (target moved.val ranks.val a.2.1) (target moved.val ranks.val b.2.1)) rows.val).map fun a => (a.1,(target moved.val ranks.val a.2.1).1,a.2.2) := by
  unfold merge.regroup
  refine Gives.step fun pieces h1 => ?_
  obtain ⟨flat,keys⟩ := cut_ok rows moved ranks _ (by simp [alloc.vec.Vec.new]) grouped pieces h1
  refine Gives.step (m := lift (alloc.vec.Vec.deref_mut pieces)) fun ⟨s,back⟩ h2 => ?_
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ok_same h2)
  refine Gives.step fun s1 h3 => ?_
  have is : s1.val = StableLists.sorted (fun a b : Piece => pairs a.1 b.1) pieces.val := by
    refine StableLists.stable_run (s := pieces.slice) (cmp := fun a b : Piece => pairs a.1 b.1) (fun a _ b _ => ?_) s1 h3
    change (do
      let x ← (ok (a.1,()) : Result ((bald_pe_write_types.OutputSectionId × Std.U32) × Unit))
      let y ← (ok (b.1,()) : Result ((bald_pe_write_types.OutputSectionId × Std.U32) × Unit))
      (Pair.Insts.CoreCmpOrd bald_pe_write_types.OutputSectionId.Insts.CoreCmpOrd core.cmp.OrdU32).cmp x.1 y.1) = _
    simp only [bind_tc_ok]
    exact pairs_ok a.1 b.1
  have keys1 : ∀ p ∈ s1.val, ∀ a ∈ p.2.val, target moved.val ranks.val a.2.1 = p.1 := fun p m => keys p ((StableLists.perm _).mem_iff.mp (is ▸ m))
  refine Gives.step fun i1 _ => Gives.step fun it _ => Gives.step fun ⟨starts1,last⟩ _ => Gives.step fun starts2 _ => Gives.step fun it2 h4 => Gives.step fun runs h5 => ?_
  obtain rfl := ok_same (show ok (⟨par,s1⟩ : rayon.slice.Iter Piece) = ok it2 from h4)
  obtain rfl := show (⟨⟨par,s1⟩,()⟩ : rayon.iter.map.Map _ _) = runs by simpa [rayon.iter.ParallelIterator.map.default] using h5
  intro r h6
  unfold bald_parallel_write.runs.collect at h6
  obtain ⟨driven,h7,h6⟩ := bound h6
  -- What each thread gets.
  have shares : driven.all = s1.val.map fun p => (⟨⟨p.2,0⟩,p.1.1⟩ : core.iter.adapters.map.Map (core.slice.iter.Iter Row) bald_pe_write_types.OutputSectionId) := by
    obtain ⟨given,drive,calls⟩ := ParLaws.driven_map _ _ h7
    rw [ParLaws.driven (ParLaws.gives_iter par s1) drive] at calls
    exact ok_same (calls.symm.trans (ParLaws.each_pure _ _ _ fun p _ => by
      obtain ⟨⟨a,b⟩,c⟩ := p
      exact (Straight.pass (x := (⟨c,0⟩ : core.slice.iter.Iter Row)) rfl _).trans rfl))
  have whole := RunsCollected.runs_all (contents := fun m : core.iter.adapters.map.Map (core.slice.iter.Iter Row) bald_pe_write_types.OutputSectionId =>
    m.iter.slice.val.map fun a : Row => (a.1,m.f,a.2.2)) (fun m hm => by
      rw [shares] at hm
      obtain ⟨p,_,rfl⟩ := List.mem_map.mp hm
      have := Iterator.Yields.map (merge.regroup.closure_2.closure.Insts.CoreOpsFunctionFnMutTupleShared8TupleInputSectionRefOutputSectionIdU64TupleInputSectionRefOutputSectionIdU64) p.1.1
        (fun a : Row => ((a.1,p.1.1,a.2.2) : Row)) (Iterator.Yields.ofSlice p.2 0) fun a _ => rfl
      simpa using this) h6
  rw [whole,shares,List.map_map]
  -- Whole pieces sort as their sections do.
  let block : Piece → (bald_pe_write_types.OutputSectionId × Std.U32) × List Row := fun p => (p.1,p.2.val)
  have blocks := StableLists.sorted_blocks (c := pairs) (fun a : Row => target moved.val ranks.val a.2.1) (blocks := pieces.val.map block) (by
    intro b m x mx
    obtain ⟨p,mp,rfl⟩ := List.mem_map.mp m
    exact keys p mp x mx)
  have through : StableLists.sorted (fun a b => pairs a.1 b.1) (pieces.val.map block) = s1.val.map block := by
    rw [is]
    exact (List.map_mergeSort (f := block) (r := fun a b : Piece => (pairs a.1 b.1).isLE) (s := fun a b => (pairs a.1 b.1).isLE) fun _ _ _ _ => rfl).symm
  rw [through,List.flatMap_map,List.flatMap_map] at blocks
  rw [show pieces.val.flatMap (fun a => (block a).2) = rows.val from flat] at blocks
  rw [← blocks,List.map_flatMap,← List.flatMap_def]
  refine List.flatMap_congr fun p m => ?_
  exact List.map_congr_left fun a ma => by rw [keys1 p m a ma]

#print axioms regroup_ok
end PeRegroup
