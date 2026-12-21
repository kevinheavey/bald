import LinkReferenceAArch64
import LinkReferenceTables

/-! Progress and coverage for the range-extension worklist. -/
namespace LinkReference.AArch64
open Arch LinkObjects LinkPlan Relr.Elf

theorem reused {j vs r v next a} (old : body vs r = some v)
    (ok : allocate j vs r = .ok (next,a)) :
    next = j ∧ a = v.toIsland ∧ a.guards r.owner = v.guards v.owner ∧
      veneerWords r a.offset =
        [word v.owner a.offset 0x58000050,word v.owner (a.offset+4) 0xd61f0200,
         ⟨v.owner,a.offset+8,.abs64,v.key,v.addend,false⟩] := by
  have same := List.find?_some old
  simp only [Bool.and_eq_true,beq_iff_eq] at same
  obtain ⟨⟨⟨⟨owner,key⟩,add⟩,_⟩,_⟩ := same
  unfold allocate at ok
  split at ok
  case h_2 => cases ok
  obtain ⟨_,_,done⟩ := bind_read ok
  rw [old] at done
  cases done
  simp [veneerWords,owner,key,add]

private theorem reserved {rs : List Fixup} {j vs next more}
    (ok : rs.foldlM reserve (j,vs) = .ok (next,more))
    (r : Fixup) (need : (stub vs r).isSome ∨ r ∈ rs) :
    (stub more r).isSome := by
  induction rs generalizing j vs with
  | nil =>
    simp at ok
    obtain ⟨rfl,rfl⟩ := ok
    simpa using need
  | cons x xs ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨⟨j',vs'⟩,first,last⟩ := bind_read ok
    obtain ⟨⟨_,off⟩,_,done⟩ := bind_read first
    cases done
    apply ih last
    rcases need with old|mem
    · obtain ⟨v,h,p⟩ := List.find?_isSome.mp old
      exact .inl (List.find?_isSome.mpr ⟨v,List.mem_cons_of_mem _ h,p⟩)
    rcases List.mem_cons.mp mem with eq|tail
    · subst r
      exact .inl (by simp [stub])
    exact .inr tail

/-- All previously covered sites stay covered. In particular every
branch that is still distant at the final placement has a veneer. -/
theorem covered {rs j vs out last} (ok : settle rs j vs = .ok (out,last))
    (r : Fixup) (need : (stub vs r).isSome ∨ r ∈ rs ∧ distant out r) :
    (stub last r).isSome := by
  induction rs,j,vs using settle.induct with
  | case1 rs j vs work done =>
    rw [settle,dite_eq_left done] at ok
    cases ok
    rcases need with old|⟨mem,far⟩
    · exact old
    simp only [work,List.partition_eq_filter_filter,List.isEmpty_iff,List.filter_eq_nil_iff] at done
    exact False.elim (done _ mem far)
  | case2 rs j vs work more ih =>
    rw [settle,dite_eq_right more] at ok
    obtain ⟨⟨k,ws⟩,batch,last⟩ := bind_read ok
    apply ih k ws last
    rcases need with old|⟨mem,far⟩
    · exact .inl (reserved batch r (.inl old))
    by_cases now : distant j r = true
    · apply Or.inl
      apply reserved batch r
      exact .inr (by simp [List.partition_eq_filter_filter,mem,now])
    exact .inr ⟨by simp [work,List.partition_eq_filter_filter,mem,now],far⟩

end LinkReference.AArch64
