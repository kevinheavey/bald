import LinkReferenceAArch64Conditional

/-! A packed continuation turns on the guard for each ordinary
transfer at the boundary. A padding instruction only crosses the
natural alignment gap to the next contribution in the same executable load. -/
namespace LinkReference.AArch64.Returns
open Arch LinkObjects LinkPlan Relr.Elf

theorem protected_row {j rs a b r}
    (pair : (a,b) ∈ neighbours j) (edge : adjacent rs (a,b))
    (row : r ∈ rs) (kind : ordinary r)
    (side : r.owner = a.part.block.id ∨ r.owner = b.part.block.id) :
    {r with relax := true} ∈ protect j rs := by
  unfold protect
  split
  · have mem : r.owner ∈ owners j rs := by
      apply List.mem_flatMap.mpr
      exact ⟨(a,b),List.mem_filter.mpr ⟨pair,edge⟩,by simp [side]⟩
    exact List.mem_map.mpr ⟨r,row,by simp [kind,mem]⟩
  rename_i skip
  have active : r.relax = true := by
    cases flag : r.relax with
    | true => rfl
    | false => exact (skip (List.any_eq_true.mpr ⟨r,row,by simp [kind,flag]⟩)).elim
  rw [← active]
  exact row

theorem padding {j ids owner gap} (mem : (owner,gap) ∈ gaps j ids) :
    0 < gap ∧ gap < 134217728 ∧ gap % 4 = 0 ∧ owner ∈ ids ∧
    ∃ a b, (a,b) ∈ neighbours j ∧ a.part.block.id = owner ∧
      a.output.region.addr = b.output.region.addr ∧
      partPermissions a.part = 5 ∧
      (a.piece.addr + a.part.size) % 4 = 0 ∧
      Packing.roundTo (max 1 b.part.alignment) (a.piece.addr + a.part.size) = b.piece.addr ∧
      a.piece.addr + a.part.size + gap = b.piece.addr := by
  obtain ⟨⟨a,b⟩,pair,ok⟩ := List.mem_filterMap.mp mem
  dsimp only at ok
  split at ok
  case isFalse => contradiction
  rename_i check
  simp only [Bool.and_eq_true,List.contains_iff_mem,beq_iff_eq,
    decide_eq_true_eq] at check
  obtain ⟨⟨⟨⟨⟨⟨⟨own,idx⟩,code⟩,align⟩,start⟩,four⟩,pos⟩,limit⟩ := check
  cases ok
  exact ⟨pos,limit,four,own,a,b,pair,rfl,idx,code,start,align,by omega⟩

theorem bridge_image {arch before ids p gap j b}
    (file : (image arch j).encode = some b)
    (chosen : (gaps before ids).lookup p.block.id = some gap)
    (live : ∀ s ∈ (bridge (gaps before ids) p).block.sites,
      s ∈ sites j.source (oracle j.source.input)) :
    let w := number b ((atId (layout j) p.block.id).file + p.size) 4
    (gap = 4 ∧ w = 0xd503201f) ∨ (w / 67108864 = 5 ∧ branchDelta w = ↑gap) := by
  obtain ⟨_,_,eq,_⟩ := List.lookup_eq_some_iff.mp chosen
  have hit : (p.block.id,gap) ∈ gaps before ids := by simp [eq]
  obtain ⟨pos,limit,four,_⟩ := padding hit
  let inst := if gap == 4 then 0xd503201f else 0x14000000 + gap / 4
  have member : word p.block.id p.size inst ∈ (bridge (gaps before ids) p).block.sites := by
    simp [bridge,chosen,inst]
  have fits : inst < 2^32 := by unfold inst; split <;> omega
  dsimp only
  rw [word_read file (live _ member) fits]
  by_cases small : gap = 4
  · exact .inl ⟨small,by simp [inst,small]⟩
  right
  have step : branch 5 ↑gap = .ok inst := by
    rw [branch_exact]
    simp [inst,small]
    omega
  exact branch_read step

end LinkReference.AArch64.Returns
