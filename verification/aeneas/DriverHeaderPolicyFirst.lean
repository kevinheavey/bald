import DriverRoutePagesPass

/-! Identify the first permission tested by the GNU header policy using
the section order and the actual LOAD builder. -/
open Aeneas Aeneas.Std Result
namespace DriverHeaderPolicy
open LoadStage DriverRoutePages DriverAddressPass DriverAddressPass.Route
open SystemLink.Meaning
open bald_layout_assign_addresses (AddressInputs)

variable {ss : List Step.Section} {xs : Slice Step.Section}
  {i : AddressInputs (σ := Unit)} {p : Selection}
  {v : alloc.vec.Vec Seg.Segment} {n : Std.Usize} {o : bald_layout_default_addresses.Options}

/-- Position zero is covered, and a later LOAD cannot cover it. -/
theorem first (b : Batch xs i.order ss) (groups : Groups ss v) :
    ∃ x g, ss[0]? = some x ∧ v.val[0]? = some g ∧
      g.flags = SectionLoads.perm (grouped x) := by
  have pos := List.length_pos_iff.mpr b.ne
  have f := List.getElem?_eq_getElem pos
  obtain ⟨g,m,lo,hi⟩ := groups.every 0 (grouped ss[0]) (by simpa using pos)
    (by simp [f]) (b.ordered _ (List.getElem_mem pos)).bits.1
  refine ⟨_,g,f,?_,((permission b.ordered groups g m).2 0 _ lo hi f).symm⟩
  have ord := groups.order
  cases e : v.val with
  | nil => simp [e] at m
  | cons a rest =>
    rw [e,List.pairwise_cons] at ord
    rw [e,List.mem_cons] at m
    rcases m with rfl | h
    · rfl
    · exact absurd (ord.1 g h) (Nat.not_lt.mpr (Nat.le_trans lo (Nat.zero_le _)))

/-- Recover the grouping for the vector named by Plan, without assuming a
relation between the first ordered section and the first segment. -/
theorem groupedPlan (b : Batch xs i.order ss) (site : Site i p)
    (ro : i.rosegment = true) (xo : i.control.xosegment = false)
    (readable : i.execute_only = false) (page : p.options.pageSize = 4096)
    (h : Plan i p xs v n o) : Groups ss v := by
  obtain ⟨w,_,groups,run⟩ := build b.row b.ordered i.base i.section_start site.starts
  have pg : i.page = 4096#u64 := UScalar.eq_of_val_eq (site.page.trans page)
  have same := h.built
  rw [ro,xo,readable,pg,run] at same
  obtain rfl := (Prod.mk.inj (DefaultStage.inj same)).1
  exact groups

#print axioms first
#print axioms groupedPlan
end DriverHeaderPolicy
