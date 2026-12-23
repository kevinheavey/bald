import BaseBlocks
import ParLaws

/-! `build_reloc` sorts the sites in parallel, and then writes the blocks of the reference. -/
open Aeneas Aeneas.Std Result bald_pe_write_reloc
open PeBytes (raw)
open BaseBlocks
namespace BaseSort

/-- The sites in the order of the section: sites with one address keep their order. -/
def ordered (sites : List Site) : List Site := sites.mergeSort fun a b => decide (a.1.val ≤ b.1.val)

theorem sorts (par : bald_par.Par) (s : Slice Site) :
    ∃ out, par.sort_by_key core.cmp.OrdU64 build_reloc.closure.Insts.CoreOpsFunctionFnTupleShared2PairU64U16U64 s () = ok out ∧
      out.val = ordered s.val := by
  obtain ⟨out,run,is⟩ := ParLaws.stable_ok (s := s) (ParLaws.order_nat (fun a : Site => a.1.val)
    (cmp := bald_par.sort.keyed core.cmp.OrdU64 build_reloc.closure.Insts.CoreOpsFunctionFnTupleShared2PairU64U16U64 ())
    fun a _ b _ => by
      obtain ⟨a,_⟩ := a
      obtain ⟨b,_⟩ := b
      change Std.bind (ok a) (fun x => Std.bind (ok b) fun y => core.cmp.OrdU64.cmp x y) = _
      simp only [bind_ok])
  refine ⟨out,run,is.trans ?_⟩
  unfold ordered
  congr 1
  funext a b
  rw [← decide_not]
  exact decide_eq_decide.mpr Nat.not_lt

private theorem refused (e : BlockError) :
    build_reloc.closure_1.Insts.CoreOpsFunctionFnOnceTupleBlockErrorError.call_once () e = ok () := by
  cases e with
  | Kind k =>
    change Std.bind (ok _) (fun _ => Std.bind (ok _) fun _ => Std.bind (ok ()) fun _ => ok ()) = _
    simp only [bind_ok]
    exact bind_ok () _
  | Size =>
    change Std.bind (ok _) (fun _ => Std.bind (ok ()) fun _ => ok ()) = _
    simp only [bind_ok]
    exact bind_ok () _
  | Page e => rfl
  | Length e => rfl

/-- Whatever the schedule, the section holds the blocks of the sorted sites, or a site is unfit. -/
theorem build_reloc_refines (par : bald_par.Par) (sites : Slice Site) (room : 16*sites.val.length ≤ Std.Usize.max) :
    build_reloc par sites ⦃ r => match r with
      | .Ok out => raw out.val = (PeLink.Tables.pages ((ordered sites.val).map field)).flatMap PeLink.Tables.blockBytes ∧
          ∀ s ∈ sites.val, s.1.val < 2^32 ∧ s.2.val < 16
      | .Err _ => Bad sites.val ⦄ := by
  have perm : (ordered sites.val).Perm sites.val := List.mergeSort_perm _ _
  by_cases none : sites.val = []
  · unfold build_reloc
    simp [core.slice.Slice.is_empty,none,ordered,PeLink.Tables.pages,PeBytes.raw]
  have some : ¬ sites.length = 0 := by simpa using none
  obtain ⟨sorted,copied,same⟩ := Straight.result (alloc.slice.Slice.to_vec_spec
    (core.clone.CloneTuple2 core.clone.CloneU64 core.clone.CloneU16) sites fun ⟨x,y⟩ _ => by
      simp [core.clone.CloneTuple2.clone])
  subst same
  obtain ⟨out,sort,is⟩ := sorts par sorted.slice
  have spec := base_blocks_refines out (by rw [is,perm.length_eq]; exact room)
  have view : alloc.vec.Vec.deref ⟨out⟩ = out := Slice.ext _ _ (Slice.from_val _ _)
  have shape : build_reloc par sorted.slice = Std.bind (base_blocks out) fun r =>
      core.result.Result.map_err build_reloc.closure_1.Insts.CoreOpsFunctionFnOnceTupleBlockErrorError r () := by
    unfold build_reloc
    simp only [core.slice.Slice.is_empty,some,decide_false,bind_ok,copied,alloc.vec.Vec.deref_mut,lift,
      Bool.false_eq_true,ite_false]
    refine (Straight.pass sort _).trans ?_
    simp only [view]
  rw [shape]
  apply WP.spec_bind spec
  rintro (written | error) h
  · simp only [core.result.Result.map_err,WP.spec_ok]
    rw [is] at h
    exact ⟨h.1,fun s hs => h.2 s (perm.mem_iff.mpr hs)⟩
  · have bad : Bad sorted.slice.val := by
      rw [is] at h
      rcases h with ⟨s,hs,why⟩ | long
      · exact .inl ⟨s,perm.mem_iff.mp hs,why⟩
      · exact .inr (by rwa [perm.length_eq] at long)
    simpa [core.result.Result.map_err,refused] using bad

#print axioms build_reloc_refines
end BaseSort
