import LinkReferenceAArch64
import LinkReferenceTables

/-! Progress and coverage for the range-extension worklist. -/
namespace LinkReference.AArch64
open Arch LinkObjects LinkPlan Relr.Elf

theorem reused {short j vs r v next a} (old : body vs r = some v)
    (ok : allocate short j vs r = .ok (next,a)) :
    next = j ∧ a = v.toIsland ∧ a.guards r.owner = v.guards v.owner ∧
      veneerWords r a.offset =
        [word v.owner a.offset 0x58000050,word v.owner (a.offset+4) 0xd61f0200,
         ⟨v.owner,a.offset+8,.abs64,v.key,v.addend,false⟩] := by
  have same := List.find?_some old
  simp only [Bool.and_eq_true,beq_iff_eq] at same
  obtain ⟨⟨⟨⟨⟨owner,key⟩,add⟩,_⟩,_⟩,_⟩ := same
  unfold allocate at ok
  split at ok
  case h_2 => cases ok
  obtain ⟨_,_,done⟩ := bind_read ok
  rw [old] at done
  cases done
  simp [veneerWords,owner,key,add]

private theorem reserved {short rs : List Fixup} {j vs next more}
    (ok : rs.foldlM (reserve short) (j,vs) = .ok (next,more))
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

theorem completed {paths j vs out last} (ok : complete paths j vs = .ok (out,last)) :
    last = vs ∧ out.source.input = j.source.input ∧ layout out = layout j := by
  unfold complete at ok
  dsimp only at ok
  split at ok
  · cases ok
    exact ⟨rfl,rfl,rfl⟩
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,same,done⟩ := bind_read ok
  cases done
  exact ⟨rfl,rfl,of_decide_eq_true (checked same)⟩

/-- Filling one aligned gap adds exactly one executable word outside
the original extent. The next caller still begins at the same address. -/
theorem filled {paths j vs out last p id} (ok : complete paths j vs = .ok (out,last))
    (mem : p ∈ j.parts) (dest : id ∈ raised vs)
    (code : partPermissions p = 5) (backed : p.zeroFill = false) (count : 0 < p.size)
    (aligned : ((atId (layout j) p.block.id).address + p.size) % 4 = 0)
    (gap : (atId (layout j) id).address = (atId (layout j) p.block.id).address + p.size + 4) :
    ∃ q ∈ out.parts, q.block.id = p.block.id ∧ q.size = p.size + 4 ∧
      q.block.sites = word p.block.id p.size 0xd503201f :: p.block.sites ∧
      (atId (layout out) q.block.id).address + q.size = (atId (layout out) id).address := by
  have same := (completed ok).2.2
  have nonempty : vs.isEmpty = false := by
    cases vs with
    | nil => simp [raised] at dest
    | cons => rfl
  have found : (raised vs).any (fun k => (atId (layout j) k).address ==
      (atId (layout j) p.block.id).address + p.size + 4) = true :=
    List.any_eq_true.mpr ⟨id,dest,beq_iff_eq.mpr gap⟩
  simp only [complete,nonempty,Bool.false_eq_true,ite_false] at ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,_,done⟩ := bind_read ok
  cases done
  refine ⟨fillGap (layout j) (raised vs) (Returns.gaps j (raised vs ++ paths.map Prod.fst)) p,?_,?_⟩
  · simp only [fill]
    exact List.mem_map_of_mem mem
  rw [same]
  simp only [fillGap,code,backed,count,aligned,found]
  simp [gap,Nat.add_assoc]

/-- All previously covered sites stay covered. In particular every
branch that is still distant at the final placement has a veneer. -/
theorem covered {paths short rs j vs out last} (ok : settle paths short rs j vs = .ok (out,last))
    (r : Fixup) (need : (stub vs r).isSome ∨ r ∈ rs ∧ distant out r) :
    (stub last r).isSome := by
  induction rs,j,vs using settle.induct with
  | case1 rs j vs work done =>
    rw [settle,dite_eq_left done] at ok
    obtain ⟨rfl,input,layout⟩ := completed ok
    rcases need with old|⟨mem,far⟩
    · exact old
    simp only [distant,Fixup.destination,Fixup.winner,Fixup.place,input,layout] at far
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

/-- At the accepted placement every short body can reach its target.
The final pass still covers all branches requiring an extension. -/
theorem extended {rs j short out last} (ok : extend rs j short = .ok (out,last)) :
    (∃ allowed, settle (Returns.original j rs) allowed rs j [] = .ok (out,last)) ∧
    ∀ r ∈ rs, ∀ v, stub last r = some v → v.jump = true →
      inRange (r.destination out - ↑((atId (layout out) r.owner).address + v.offset)) = true := by
  induction short using extend.induct rs with
  | case1 short ih =>
    rw [extend] at ok
    obtain ⟨⟨placed,vs⟩,pass,done⟩ := bind_read ok
    dsimp only at done
    split at done
    · rename_i stable
      cases done
      refine ⟨⟨_,pass⟩,?_⟩
      intro r mem v found isJump
      simp only [List.isEmpty_iff,List.filter_eq_nil_iff] at stable
      have clean := stable r mem
      simpa [displaced,found,isJump] using clean
    split at done
    · rename_i less
      have again := ih placed vs
      simp only [List.unattach_filter, List.unattach_attach] at again
      exact again less done
    cases done

end LinkReference.AArch64
