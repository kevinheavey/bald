import LinkReferencePPC64Short

/-! Witness the original TOC operands and the new address. A signed
low displacement has zero adjusted high half. -/
namespace LinkReference.Arch.Infer.PowerShort
open LinkObjects LinkPlan Relr.Elf PPC64

theorem independent_operands {rd w} (ok : independent rd w) :
    w = nop ∨ (w / 2^21 % 32 ≠ rd ∧
      ((w / 2^26 = 62 ∧ w / 65536 % 32 = 1 ∧ w % 4 = 0) ∨
       (w / 2^26 = 14 ∧ w / 65536 % 32 = 0 ∧ w / 2^21 % 32 ≠ 2))) := by
  simpa [independent,and_assoc] using ok

theorem signed_address {dest : Int} {base original value : Nat}
    (ok : immediate 47 original (dest - base) = .ok value) :
    (dest - base + 32768) / 65536 = 0 ∧ value < 65536 ∧
      (base : Int) + signed value 65536 = dest := by
  simp [immediate,ds,need,Bind.bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  simp only [Except.ok.injEq] at ok
  subst value
  rename_i limit
  split at limit <;> try contradiction
  unfold signed
  split <;> omega

theorem observed {v p hi lo} (ok : observe v p hi = some lo) :
    hi.code = 50 ∧ hi.width = 4 ∧ 2 < reg hi ∧ hi.original/65536 = high (reg hi) ∧
    lo ∈ p.rows ∧ lo.owner = hi.owner ∧ lo.code = 48 ∧ lo.width = 2 ∧
    lo.key = hi.key ∧ lo.addend = hi.addend ∧
    (∃ code ∈ p.job.parts, code.block.id = hi.owner ∧ closed p code hi lo ∧
      ∀ s ∈ half lo.owner (lo.offset+2) (low (reg hi) (reg hi)), s ∈ code.block.sites) ∧
    (∃ pc tail w, v.pc hi = some pc ∧ v.pc lo = some tail ∧ pc%4 = 0 ∧
      v.read pc 4 = some nop ∧ v.read tail 4 = some w ∧ w/65536 = low (reg hi) 2 ∧
      ∀ i < (lo.offset-hi.offset)/4-1, ∃ inst, v.read (pc+4+i*4) 4 = some inst ∧
        independent (reg hi) inst) := by
  simp only [observe,Bind.bind,Option.bind_eq_some_iff,pure] at ok
  obtain ⟨_,tag,pc,atHi,_,head,hit⟩ := ok
  split at hit <;> try contradiction
  rename_i lower found
  simp only [Option.bind_eq_some_iff,Option.some.injEq] at hit
  obtain ⟨code,lookup,_,both,_,sites,tail,atLo,w,last,_,ops,_,schedule,rfl⟩ := hit
  have row := List.mem_filter.mp (show lower ∈ p.rows.filter (lowFor hi) by simp [found])
  have block := List.find?_some lookup
  simp [guard,lowFor,and_assoc,List.all_eq_true] at tag both sites head ops schedule row block
  obtain ⟨codeHi,widthHi,_,_,regHi,original⟩ := tag
  obtain ⟨mem,owner,codeLo,widthLo,key,addend,_⟩ := row
  refine ⟨codeHi,widthHi,regHi,original,mem,owner,codeLo,widthLo,key,addend,
    ⟨code,List.mem_of_find?_eq_some lookup,block,both.2,sites⟩,
    pc,tail,w,atHi,atLo,head.1,head.2,last,ops,?_⟩
  intro i valid
  specialize schedule i valid
  cases step : v.read (pc+4+i*4) 4 with
  | none => simp [step] at schedule
  | some inst => exact ⟨inst,rfl,by simpa [step] using schedule⟩

end LinkReference.Arch.Infer.PowerShort
