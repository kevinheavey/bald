import LayoutAssignFinish
import LoopRun

/-! **The page that the headers state.** An x86-64 link that names its page states it. Any other link states 4096. The sections can still have been placed with
larger pages, because of `-z common-page-size`, and then segments with a larger alignment state at least the larger page. -/
open Aeneas Aeneas.Std Result bald_layout_assign_finish
set_option linter.unusedSimpArgs false
namespace FinishPages
abbrev Segment := bald_layout_placement.Segment

def raised (page stated : Std.U64) (s : Segment) : Segment :=
  { s with align := if s.align > stated then core.cmp.impls.OrdU64.max page s.align else s.align }

private theorem loop_ (page n : Std.U64) (segments : Slice Segment) :
    ∃ out, pages.stated_loop segments page n 0#usize = ok out ∧ out.val = segments.val.map (raised page n) := by
  obtain ⟨out,run,e⟩ := LoopRun.run (fun a => pages.stated_loop.body page n a.1 a.2) segments.val.length
    (fun k a => a.2.val = k ∧ k ≤ segments.val.length ∧ a.1.val = (segments.val.take k).map (raised page n) ++ segments.val.drop k)
    (fun r => r.val = segments.val.map (raised page n)) (by
      rintro k ⟨segs,index⟩ ⟨rfl,le,e⟩
      dsimp only at le e ⊢
      have len : segs.val.length = segments.val.length := by rw [e]; simp; omega
      unfold pages.stated_loop.body
      by_cases lt : index.val < segments.val.length
      · obtain ⟨j,j1,j1',j2⟩ := LoopRun.up index (by have := segments.property; omega)
        have size : ((segments.val.take index.val).map (raised page n)).length = index.val := by simp; omega
        have h : segs.val[index.val]? = some segments.val[index.val] := by
          rw [e,List.getElem?_append_right (by omega),size,Nat.sub_self,List.getElem?_drop]
          exact List.getElem?_eq_getElem lt
        refine .inl ⟨(segs.set index (raised page n segments.val[index.val]),j),?_,lt,j2,lt,?_⟩
        · rw [ite_eq_left (by simp only [UScalar.lt_equiv,Slice.len_val]; show index.val < segs.val.length; omega),LoopRun.slot h]
          have pick : (if segments.val[index.val].align > n then ok (core.cmp.impls.OrdU64.max page segments.val[index.val].align)
              else ok segments.val[index.val].align) = ok (raised page n segments.val[index.val]).align := by unfold raised; dsimp only; split <;> rfl
          simp only [bind_ok]
          refine (Straight.pass pick _).trans ?_
          simp only [j1,j1',lift,bind_ok]; rfl
        · dsimp only
          rw [Slice.set_val_eq,e,List.set_append_right _ _ (by omega),size,Nat.sub_self,List.drop_eq_getElem_cons lt,List.set_cons_zero,
            List.take_add_one,List.getElem?_eq_getElem lt,List.map_append]
          simp only [Option.toList_some,List.map_cons,List.map_nil,List.append_assoc,List.cons_append,List.nil_append]
      · refine .inr ⟨segs,by rw [ite_eq_right (by simp only [UScalar.lt_equiv,Slice.len_val]; show ¬index.val < segs.val.length; omega)],?_⟩
        rw [e,List.take_of_length_le (by omega),List.drop_of_length_le (by omega),List.append_nil])
    0 (segments,0#usize) ⟨rfl,Nat.zero_le _,by simp⟩
  exact ⟨out,run,e⟩

/-- `asked` says that the link names its page, and `page` is the one that the sections were placed with. -/
theorem stated_page (segments : Slice Segment) (page : Std.U64) (asked : Bool) :
    ∃ n out, pages.stated segments page false asked .X86_64 = ok (n,out) ∧ n = (if asked then page else 4096#u64) ∧
      out.val = if n.val < page.val then segments.val.map (raised page n) else segments.val := by
  have family : bald_elf_types.Arch.is_x86_family .X86_64 = ok true := by simp [bald_elf_types.Arch.is_x86_family,bald_elf_types.Arch.is_x86_64]
  have own : bald_elf_types.Arch.default_max_page_size .X86_64 = ok 4096#u64 := by simp [bald_elf_types.Arch.default_max_page_size]
  cases asked with
  | true => exact ⟨page,segments,by simp [pages.stated],rfl,by simp⟩
  | false =>
    by_cases less : 4096 < page.val
    · obtain ⟨out,run,e⟩ := loop_ page 4096#u64 segments
      exact ⟨4096#u64,out,by simp [pages.stated,family,own,less,run],rfl,by rw [ite_eq_left (by simpa using less)]; exact e⟩
    · exact ⟨4096#u64,segments,by simp [pages.stated,family,own,less],rfl,by rw [ite_eq_right (by simpa using less)]⟩

#print axioms stated_page
end FinishPages
