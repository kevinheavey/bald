import LinkReferenceRiscVBaseProofs
import LinkReferenceRiscVAddressProofs

/-! RV64 direct address loads preserve call rows and pass through
the same checked layout and instruction encoders as indirect loads. -/
namespace LinkReference.RiscV.GotRelax
open Arch LinkObjects LinkPlan Relr.Elf

private theorem guarded {p : Prop} [Decidable p] {x} (ok : (guard p : Option Unit) = some x) : p := by
  by_cases h : p
  · exact h
  simp [guard,h,failure] at ok

theorem matched {j rs r hi} (ok : pair j rs r = some hi) :
    hi ∈ rs ∧ hi.code = 20 ∧ hi.relax = true ∧ hi.addend = 0 ∧
    ∃ lo, rs.filter (anchored j hi) = [lo] ∧
      lo.owner = hi.owner ∧ lo.offset = hi.offset+4 ∧ lo.code = 24 ∧ lo.relax = true ∧
      lo.addend = 0 ∧ lo.original % 1048576 = 0x3003 + hi.original/128%32*32896 ∧
      alternateEntry j rs lo.owner lo.offset = false ∧
      pinned j rs hi = false ∧ pinned j rs lo = false := by
  simp only [pair, Bind.bind, Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,h,found,_,upper,_,_,low⟩ := ok
  split at low
  · rename_i lo hits
    simp only [Option.bind_eq_some_iff,pure,Option.some.injEq] at low
    obtain ⟨_,lower,_,_,_,_,_,safe,_,_,rfl⟩ := low
    have place := List.find?_some found
    have a := guarded upper
    have b := guarded lower
    have c := guarded safe
    simp only [Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at place a b c
    obtain ⟨⟨⟨relax,zero⟩,_⟩,_⟩ := a
    obtain ⟨⟨⟨⟨⟨⟨owner,off⟩,kind⟩,hint⟩,addend⟩,_⟩,inst⟩ := b
    exact ⟨List.mem_of_find?_eq_some found,place.2,relax,zero,lo,hits,owner,
      by rw [off,place.1.2],kind,hint,addend,inst,c.1.1,c.1.2,c.2⟩
  cases low

/-- Choosing direct address loads leaves every unrelated row intact. -/
theorem retained {j rs use k result r} (ok : direct j rs use = .ok (k,result))
    (row : r ∈ rs) (kind : r.code ≠ 20 ∧ r.code ≠ 24) : r ∈ result := by
  unfold direct at ok
  split at ok
  · cases ok
    exact row
  obtain ⟨_,_,next⟩ := bind_read ok
  obtain ⟨_,_,done⟩ := bind_read next
  cases done
  unfold rows
  split
  · apply List.mem_map.mpr
    exact ⟨r,row,by simp [convert,kind]⟩
  exact row

/-- Either use the original plan, or recompute the GOT and all
addresses for the direct plan. Both go through the full solver. -/
theorem selected {base initial rs j} (linked : (wrap base).relocate initial rs = .ok j) :
    ∃ k result, ((k = initial ∧ result = rs) ∨
      (base.mayRelax = true ∧ ∃ use, direct initial rs use = .ok (k,result))) ∧
      base.relocate k result = .ok j := by
  simp only [wrap] at linked
  split at linked
  · rename_i opt
    simp only [Bool.and_eq_true] at opt
    cases step : attempt base initial rs (fun _ => true) with
    | ok out =>
      rw [step] at linked
      cases linked
      obtain ⟨⟨k,result⟩,chosen,done⟩ := bind_read step
      exact ⟨k,result,.inr ⟨opt.1,_,chosen⟩,done⟩
    | error =>
      rw [step] at linked
      cases retry : attempt base initial rs (nearby initial) with
      | ok out =>
        simp only [retry] at linked
        cases linked
        obtain ⟨⟨k,result⟩,chosen,done⟩ := bind_read retry
        exact ⟨k,result,.inr ⟨opt.1,_,chosen⟩,done⟩
      | error =>
        simp only [retry] at linked
        exact ⟨_,_,.inl ⟨rfl,rfl⟩,linked⟩
  exact ⟨_,_,.inl ⟨rfl,rfl⟩,linked⟩

theorem call_image {flags relax gp initial rs out b r}
    (linked : (wrap (backend flags relax gp)).relocate initial rs = .ok out)
    (file : (image (wrap (backend flags relax gp)) out).encode = some b)
    (row : r ∈ rs) (kind : r.code = 18 ∨ r.code = 19) :
    ∃ k result last edits placed,
      ((k = initial ∧ result = rs) ∨
        (relax = true ∧ ∃ use, direct initial rs use = .ok (k,result))) ∧
      padding k result last = .ok edits ∧ resize edits k = .ok placed ∧
      last.filterMap (widen k placed edits) = last ∧
      layout out = layout placed ∧ CallResult out b (moveFixup k edits r) := by
  obtain ⟨k,result,plan,done⟩ := selected linked
  have mem : r ∈ result := by
    rcases plan with ⟨_,rfl⟩ | ⟨_,_,chosen⟩
    · exact row
    exact retained chosen row (by omega)
  obtain ⟨last,edits,placed,proof⟩ := RiscV.call_image done file mem kind
  exact ⟨k,result,last,edits,placed,plan,proof⟩

end LinkReference.RiscV.GotRelax
