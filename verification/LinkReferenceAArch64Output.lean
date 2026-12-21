import LinkReferenceArchOutput

/-! Read an AArch64 control transfer from the bytes of a successful
link. Long branches land on an actual literal-load/BR sequence. -/
namespace LinkReference.AArch64
open LinkObjects LinkPlan LinkResolve Relr.Elf Arch

def Reaches (j : Job) (b : ByteArray) (r : Fixup) : Prop :=
  let w := number b (r.file j) 4
  let addr := (r.place j : Int) + branchDelta w
  let base := atId (layout j) r.owner
  w / 67108864 = opcode r ∧
  if fallthrough r j then addr = (r.place j : Int) + 4
  else addr = r.destination j ∨
    ∃ off : Nat, addr = (base.address : Int) + ↑off ∧
      number b (base.file + off) 4 = 0x58000050 ∧
      number b (base.file + (off+4)) 4 = 0xd61f0200 ∧
      (number b (base.file + (off+8)) 8 : Int) = r.destination j

theorem branch_site {j b r w delta} (ok : (image backend j).encode = some b)
    (encoded : branch (opcode r) delta = .ok w)
    (row : word r.owner r.offset w ∈ sites j.source (oracle j.source.input)) :
    number b (r.file j) 4 / 67108864 = opcode r ∧
      branchDelta (number b (r.file j) 4) = delta := by
  obtain ⟨op,d⟩ := branch_read encoded
  have fits : w < 2^32 := by
    unfold opcode at op
    split at op <;> omega
  rw [Fixup.file,word_read ok row fits]
  exact ⟨op,d⟩

theorem transfer_read {j b r v ws} (ok : (image backend j).encode = some b)
    (enc : transferPlan j v r = .ok ws)
    (live : ∀ s ∈ ws, s ∈ sites j.source (oracle j.source.input)) : Reaches j b r := by
  obtain ⟨_,_,more⟩ := bind_read enc
  unfold Reaches
  dsimp only
  by_cases skip : fallthrough r j = true
  · rw [ite_eq_left skip] at more ⊢
    obtain ⟨w,br,done⟩ := bind_read more
    cases done
    obtain ⟨op,d⟩ := branch_site ok br (live _ (by simp))
    exact ⟨op,by rw [d]⟩
  rw [ite_eq_right skip] at more ⊢
  obtain ⟨_,bounds,next⟩ := bind_read more
  have valid := of_decide_eq_true (checked bounds)
  cases v with
  | none =>
    obtain ⟨w,br,done⟩ := bind_read next
    cases done
    obtain ⟨op,d⟩ := branch_site ok br (live _ (by simp))
    exact ⟨op,.inl (by rw [d]; omega)⟩
  | some v =>
    obtain ⟨_,_,step⟩ := bind_read next
    obtain ⟨_,_,more⟩ := bind_read step
    obtain ⟨w,br,done⟩ := bind_read more
    cases done
    obtain ⟨op,d⟩ := branch_site ok br (live _ (by simp))
    refine ⟨op,.inr ⟨v.offset,by rw [d]; omega,?_,?_,?_⟩⟩
    · exact word_read ok (live _ (by simp [veneerWords])) (by decide)
    · exact word_read ok (live _ (by simp [veneerWords])) (by decide)
    · rw [literal64_read ok (live _ (by simp [veneerWords])) valid]
      omega

theorem branch_image {initial rs j b r}
    (linked : backend.relocate initial rs = .ok j)
    (file : (image backend j).encode = some b)
    (row : r ∈ rs) (kind : r.code = 282 ∨ r.code = 283) : Reaches j b r := by
  obtain ⟨_,_,more⟩ := bind_read linked
  obtain ⟨⟨placed,vs⟩,_,done⟩ := bind_read more
  obtain ⟨input,placement,encoded⟩ := materialized done
  obtain ⟨ws,enc,live⟩ := encoded r row
  apply transfer_read (v := stub vs r) file _ live
  have test : (r.code == 282 || r.code == 283) = true := by simp [kind]
  rw [encode,ite_eq_left test] at enc
  simpa only [transferPlan,fallthrough,Fixup.winner,Fixup.destination,Fixup.place,input,placement]
    using! enc

end LinkReference.AArch64
