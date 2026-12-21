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
      exact ⟨(a.part.block.id,b.part.block.id),
        List.mem_map.mpr ⟨(a,b),List.mem_filter.mpr ⟨pair,edge⟩,rfl⟩,by simp [side]⟩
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
      partPermissions a.part = 5 ∧ partPermissions b.part = 5 ∧
      a.part.zeroFill = false ∧ b.part.zeroFill = false ∧
      (a.piece.addr + a.part.size) % 4 = 0 ∧
      Packing.roundTo (alignment a b) (a.piece.addr + a.part.size) = b.piece.addr ∧
      a.piece.addr + a.part.size + gap = b.piece.addr := by
  obtain ⟨⟨a,b⟩,pair,ok⟩ := List.mem_filterMap.mp mem
  dsimp only at ok
  split at ok
  case isFalse => contradiction
  rename_i check
  simp only [Bool.and_eq_true,List.contains_iff_mem,beq_iff_eq,
    Bool.not_eq_true',decide_eq_true_eq] at check
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨own,idx⟩,code⟩,dest⟩,first⟩,next⟩,align⟩,start⟩,four⟩,pos⟩,limit⟩ := check
  cases ok
  exact ⟨pos,limit,four,own,a,b,pair,rfl,idx,code,dest,first,next,start,align,by omega⟩

private theorem final_round {paths short rs j vs out last}
    (ok : settle paths short rs j vs = .ok (out,last)) :
    ∃ k, complete paths k last = .ok (out,last) := by
  induction rs,j,vs using settle.induct with
  | case1 rs j vs work done =>
    rw [settle,dite_eq_left done] at ok
    obtain rfl := (completed ok).1
    exact ⟨j,ok⟩
  | case2 rs j vs work more ih =>
    rw [settle,dite_eq_right more] at ok
    obtain ⟨⟨k,ws⟩,_,step⟩ := bind_read ok
    exact ih k ws step

/-- After all retries the same pair is still consecutive. The end of
the first input, including any guards, either meets the next input or
has a checked instruction-width gap with a representable displacement. -/
theorem preserved {j rs short out vs left right}
    (placed : extend rs j short = .ok (out,vs)) (moved : vs.isEmpty = false)
    (edge : (left,right) ∈ original j rs) :
    ∃ k a b, layout out = layout k ∧ (a,b) ∈ neighbours k ∧
      a.part.block.id = left ∧ b.part.block.id = right ∧
      (a.piece.addr + a.part.size = b.piece.addr ∨
        ∃ gap, (gaps k (raised vs ++ (original j rs).map Prod.fst)).lookup left = some gap ∧
          gap > 0 ∧ gap < 134217728 ∧ gap % 4 = 0 ∧
          a.piece.addr + a.part.size + gap = b.piece.addr) := by
  obtain ⟨⟨_,pass⟩,_⟩ := extended placed
  obtain ⟨k,ok⟩ := final_round pass
  have same := (completed ok).2.2
  simp only [complete,moved,Bool.false_eq_true,ite_false] at ok
  obtain ⟨_,test,_⟩ := bind_read ok
  have reach := List.all_eq_true.mp (checked test) (left,right) edge
  obtain ⟨⟨a,b⟩,pair,h⟩ := List.any_eq_true.mp reach
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨src,dst⟩,distance⟩ := h
  refine ⟨k,a,b,same,pair,src,dst,?_⟩
  cases selected : (gaps k (raised vs ++ (original j rs).map Prod.fst)).lookup left with
  | none => exact .inl (by simpa [selected] using distance)
  | some gap =>
    obtain ⟨_,_,eq,_⟩ := List.lookup_eq_some_iff.mp selected
    have hit : (left,gap) ∈ gaps k (raised vs ++ (original j rs).map Prod.fst) := by simp [eq]
    obtain ⟨pos,limit,four,_⟩ := padding hit
    exact .inr ⟨gap,rfl,pos,limit,four,by simpa [selected] using distance⟩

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
