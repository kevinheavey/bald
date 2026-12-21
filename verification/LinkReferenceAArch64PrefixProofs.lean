import LinkReferenceAArch64Prefix
import LinkReferenceArchOutput

/-! A leading reservation keeps all relative offsets inside the original
contribution. The entry guard skips the full reservation and alignment. -/
namespace LinkReference.AArch64.Prefix
open Arch LinkObjects LinkPlan Relr.Elf

/-- Each retry starts at the original placement. Only candidate sites
supplied to the planner can request leading islands. -/
theorem planned {p before pending out} (ok : plan p before pending = .ok out) :
    ∃ rs, (∀ r ∈ rs, r ∈ before ∨ r ∈ pending) ∧
      resize p (p.job.parts.filterMap (space rs)) = .ok out := by
  induction before,pending using plan.induct p with
  | case1 before pending slots ih =>
    rw [plan] at ok
    obtain ⟨trial,moved,last⟩ := bind_read ok
    have stop : pure trial = (Except.ok out : ResultOf InputPlan) →
        ∃ rs, (∀ r ∈ rs, r ∈ before ∨ r ∈ pending) ∧
          resize p (p.job.parts.filterMap (space rs)) = .ok out := by
      intro done
      cases done
      exact ⟨before,fun _ h => Or.inl h,moved⟩
    split at last
    · exact stop last
    split at last
    case h_2 => exact stop last
    dsimp only at last
    split at last
    · exact stop last
    rename_i vs _ more
    have eq : slots = p.job.parts.filterMap (space before) := by simp [slots]
    rw [eq] at ih
    obtain ⟨rs,chosen,resized⟩ := ih vs more last
    refine ⟨rs,?_,resized⟩
    intro r mem
    specialize chosen r mem
    simp only [List.partition_eq_filter_filter,List.mem_append,List.mem_filter] at chosen
    rcases chosen with (⟨h,_⟩ | h) | ⟨h,_⟩
    · exact Or.inr h
    · exact Or.inl h
    · exact Or.inr h

theorem ordered (rs : List Fixup) : (order rs).Perm rs := by
  simp only [order,List.partition_eq_filter_filter]
  apply List.Perm.trans ((List.mergeSort_perm _ _).append_right _)
  exact List.filter_append_perm _ rs

/-- Each allocation ends exactly where the previous one began,
keeps the next free boundary aligned and leaves the entry guard
intact. The body sits as close as possible to the original caller. -/
theorem packed {pos : Nat} {jump : Bool} (aligned : pos % 8 = 0)
    (room : (if jump then 8 else 24) + 4 ≤ pos) :
    let a := island (leadingStart pos jump) true jump
    4 ≤ a.first ∧ a.first % 8 = 0 ∧ a.stop = pos ∧
      a.offset + (if jump then 4 else 16) = pos := by
  cases jump <;> simp [island,leadingStart,Island.stop] at room ⊢ <;> omega

/-- The first leading site found after sorting still carries exactly
the sequential edges from before the reservation. The current layout
need not be the layout in which those edges were discovered. -/
theorem restored {p slots out s} (ok : resize p slots = .ok out)
    (changed : slots.isEmpty = false) (found : out.rows.findSome? Fixup.leading = some s)
    (j : Job) : Returns.original j out.rows = Returns.edges p.job p.rows := by
  unfold Returns.original
  rw [found]
  obtain ⟨r,mem,site⟩ := List.exists_of_findSome?_eq_some found
  simp only [resize,changed,Bool.false_eq_true,ite_false] at ok
  obtain ⟨_,_,next⟩ := bind_read ok
  obtain ⟨_,_,done⟩ := bind_read next
  cases done
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp ((ordered _).mem_iff.mp mem)
  simp only [moveFixup] at site
  cases spaceAt : available slots q.owner <;> rw [spaceAt] at site
  case none => contradiction
  case some space =>
    simp only [Option.bind_some] at site
    split at site
    · cases site
      rfl
    contradiction

theorem distance (slots : List Space) (edges : List (Nat × Nat))
    (r q : Fixup) (same : r.owner = q.owner) :
    ((moveFixup slots r edges).offset : Int) - (moveFixup slots q edges).offset =
      (r.offset : Int) - q.offset := by
  simp only [moveFixup,same]
  omega

theorem contents {slots p s} (found : available slots p.block.id = some s) :
    (movePart slots p).size = s.amount + p.size ∧
    skip s ∈ (movePart slots p).block.sites ∧
    ∀ a ∈ p.block.sites, {a with offset := s.amount+a.offset} ∈ (movePart slots p).block.sites := by
  simp only [movePart,found,Id.run,pure]
  refine ⟨True.intro,List.mem_cons_self,?_⟩
  intro a mem
  exact List.mem_cons_of_mem _ (List.mem_map_of_mem mem)

theorem guard_image {arch j b s} (ok : (image arch j).encode = some b)
    (live : skip s ∈ sites j.source (oracle j.source.input))
    (aligned : s.amount % 8 = 0) (fits : s.amount < 134217728) :
    let w := number b (atId (layout j) s.owner).file 4
    w / 67108864 = 5 ∧ branchDelta w = s.amount := by
  have encoded : branch 5 s.amount = .ok (0x14000000 + s.amount/4) := by
    rw [branch_exact]
    omega
  have read := word_read ok live (by omega)
  rw [Nat.add_zero] at read
  rw [read]
  exact branch_read encoded

end LinkReference.AArch64.Prefix
