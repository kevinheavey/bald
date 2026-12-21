import LinkReferenceAArch64Output
import LinkReferenceAArch64Relax

/-! Read the shortened pair from the actual file and preserve the
branch theorem when pair relaxation changes the GOT and placement. -/
namespace LinkReference.AArch64.Relax
open Arch LinkObjects LinkPlan Relr.Elf

/-- Both backends encode each non-pair row independently at its final
placement, even if converting GOT loads has moved the destination.
In particular, an instruction replacement cannot be compacted again. -/
theorem independent {initial rs out r}
    (linked : AArch64.backend.relocate initial rs = .ok out ∨
      backend.relocate initial rs = .ok out)
    (row : r ∈ rs) (kind : r.code ∉ [275,277,311,312]) :
    ∃ k rows placed vs ws, extend rows k rows = .ok (placed,vs) ∧
      out.source.input = placed.source.input ∧ layout out = layout placed ∧
      encode placed vs r = .ok ws ∧
      ∀ s ∈ ws, s ∈ sites out.source (oracle out.source.input) := by
  have plan : AArch64.backend.relocate initial rs = .ok out ∨
      attempt initial rs = .ok out := by
    rcases linked with plain | opt
    · exact .inl plain
    change (match attempt initial rs with
      | .ok j => (Except.ok j : ResultOf Job)
      | .error _ => AArch64.backend.relocate initial rs) = .ok out at opt
    split at opt
    · cases opt
      exact .inr (by assumption)
    exact .inl opt
  rcases plan with plain | opt
  · obtain ⟨_,_,next⟩ := bind_read plain
    obtain ⟨⟨placed,vs⟩,position,done⟩ := bind_read next
    obtain ⟨input,placement,encoded⟩ := materialized done
    obtain ⟨ws,enc,live⟩ := encoded r row
    exact ⟨_,_,_,_,ws,position,input,placement,enc,live⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at kind
  obtain ⟨⟨_,rows⟩,chosen,next⟩ := bind_read opt
  have kept : r ∈ rows := by
    unfold direct at chosen
    split at chosen
    · cases chosen
      exact row
    obtain ⟨_,_,next⟩ := bind_read chosen
    obtain ⟨_,_,done⟩ := bind_read next
    cases done
    exact List.mem_map.mpr ⟨r,row,by simp [convert,kind.2.2.1,kind.2.2.2]⟩
  obtain ⟨_,_,next⟩ := bind_read next
  obtain ⟨⟨placed,vs⟩,position,done⟩ := bind_read next
  obtain ⟨_,enc,more⟩ := bind_read done
  obtain ⟨_,_,last⟩ := bind_read more
  cases last
  obtain ⟨input,placement,encoded⟩ := materialized enc
  obtain ⟨ws,enc,live⟩ := encoded r kept
  have plain : (r.code != 275 && r.code != 277) = true := by simp [kind.1,kind.2.1]
  rw [encodeAt,ite_eq_left plain] at enc
  exact ⟨_,_,_,_,ws,position,input,placement,enc,live⟩

theorem branch_image {initial rs j b r}
    (linked : backend.relocate initial rs = .ok j)
    (file : (image backend j).encode = some b)
    (row : r ∈ rs) (kind : r.code = 282 ∨ r.code = 283) : Reaches j b r := by
  obtain ⟨_,_,_,vs,_,_,input,placement,enc,live⟩ :=
    independent (.inr linked) row (by rcases kind with h|h <;> simp [h])
  apply transfer_read (v := stub vs r) file _ live
  have branch : (r.code == 282 || r.code == 283) = true := by simp [kind]
  rw [encode,ite_eq_left branch] at enc
  simpa only [transferPlan,fallthrough,Fixup.winner,Fixup.destination,Fixup.place,input,placement]
    using! enc

theorem compact_read {j rs l use r hi w} (ok : compact j rs l use r = some (hi,w)) :
    w < 2^32 ∧ w % 32 = hi.original % 32 ∧
      (↑(hi.place j l+4) : Int) + pageDelta w = hi.destination j l := by
  simp only [compact, Bind.bind, Option.bind_eq_some_iff, pure,
    Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨k,_,_,_,_,_,inst,step,rfl,rfl⟩ := ok
  cases enc : adr (k.original%32) (k.destination j l - ↑(k.place j l+4)) with
  | error => rw [enc] at step; cases step
  | ok out =>
    rw [enc] at step
    cases step
    obtain ⟨reg,read⟩ := adr_read (by omega) enc
    refine ⟨?_,reg,by omega⟩
    obtain ⟨_,_,done⟩ := bind_read enc
    cases done
    simp only [Nat.reducePow,Int.reducePow]
    omega

/-- Each successful compaction in a published plan has a NOP followed
by ADR, with the original destination register and the full final
symbol-plus-addend address, including page carries. -/
theorem pair_image {initial rs j b} (linked : attempt initial rs = .ok j)
    (file : (image backend j).encode = some b) :
    ∃ k rows placed vs, direct initial rs allPairs = .ok (k,rows) ∧
      extend rows k rows = .ok (placed,vs) ∧ layout j = layout placed ∧
      ∀ r ∈ rows, r.code = 275 → ∀ hi inst,
        compact placed rows (layout placed) allPairs r = some (hi,inst) →
        let w := number b (hi.file j + 4) 4
        number b (hi.file j) 4 = 0xd503201f ∧ w % 32 = hi.original % 32 ∧
        (↑(hi.place j+4) : Int) + pageDelta w = hi.destination j := by
  obtain ⟨⟨k,rows⟩,chosen,next⟩ := bind_read linked
  obtain ⟨_,_,next⟩ := bind_read next
  obtain ⟨⟨placed,vs⟩,positioned,done⟩ := bind_read next
  obtain ⟨_,enc,more⟩ := bind_read done
  obtain ⟨_,_,last⟩ := bind_read more
  cases last
  obtain ⟨input,placement,encoded⟩ := materialized enc
  refine ⟨_,_,_,_,chosen,positioned,placement,?_⟩
  intro r mem code hi inst small
  obtain ⟨ws,enc,live⟩ := encoded r mem
  simp [encodeAt,code,small] at enc
  cases enc
  obtain ⟨fits,reg,read⟩ := compact_read small
  dsimp only [Fixup.file]
  rw [word_read file (live _ (by simp [pairWords])) (by decide : 0xd503201f < 2^32),
    Nat.add_assoc,word_read file (live _ (by simp [pairWords])) fits]
  exact ⟨rfl,reg,by
    simpa only [Fixup.destination,Fixup.winner,Fixup.place,input,placement] using! read⟩

end LinkReference.AArch64.Relax
