import LinkReferenceArchOutput
import LinkReferenceRiscVProofs
import LinkReferenceRiscVFieldProofs

/-! Relate selected RISC-V call relocations to the opcodes, link
register and signed displacement in the final image, after all edits. -/
namespace LinkReference.RiscV
open LinkObjects LinkPlan Arch Relr.Elf

theorem settled {align j rs choices out} (ok : settle align j rs choices = .ok out) :
    ∃ last edits placed,
      padding j rs last = .ok edits ∧ resize edits j = .ok placed ∧
      let moved := rs.map (moveFixup j edits)
      materialize placed moved (fun r => encode align placed moved r) = .ok out := by
  generalize h : saving choices = n
  induction n using Nat.strongRecOn generalizing choices with
  | ind n ih =>
    rw [settle] at ok
    obtain ⟨edits,aligns,next⟩ := bind_read ok
    obtain ⟨placed,layout,done⟩ := bind_read next
    dsimp only at done
    split at done
    · rename_i less
      exact ih _ (h ▸ less) done rfl
    exact ⟨_,_,_,aligns,layout,done⟩

def CallResult (j : Job) (b : ByteArray) (r : Fixup) : Prop :=
  let delta := r.destination j - r.place j
  let rd := r.original / 2^32 / 128 % 32
  let w := number b (r.file j) 4
  let h := number b (r.file j) 2
  let lo := number b (r.file j+4) 4
  (r.width = 2 ∧ rd = 0 ∧ h / 8192 = 5 ∧ h % 4 = 1 ∧ cjDelta h = delta) ∨
  (r.width = 4 ∧ w % 4096 = 111 + rd*128 ∧ jalDelta w = delta) ∨
  (r.width = 8 ∧ w % 4096 = r.original % 2^32 % 4096 ∧
    lo % 1048576 = r.original / 2^32 % 1048576 ∧ pairDelta w lo = delta)

private theorem pair_fits {upper lower delta a b} (ok : pair upper lower delta = .ok (a,b)) :
    a < 2^32 ∧ b < 2^32 := by
  obtain ⟨_,_,done⟩ := bind_read ok
  simp only [pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at done
  omega

theorem call_read {arch j b align r ws} (ok : (image arch j).encode = some b)
    (enc : call align j r = .ok ws)
    (live : ∀ s ∈ ws, s ∈ sites j.source (oracle j.source.input)) : CallResult j b r := by
  obtain ⟨_,_,next⟩ := bind_read enc
  obtain ⟨_,_,next⟩ := bind_read next
  unfold CallResult
  dsimp only [Fixup.file]
  split at next
  · rename_i narrow
    obtain ⟨_,reg,more⟩ := bind_read next
    obtain ⟨h,br,done⟩ := bind_read more
    cases done
    have bits := cj_read br
    refine .inl ⟨beq_iff_eq.mp narrow,beq_iff_eq.mp (checked reg),?_⟩
    rw [half_read ok live (by omega)]
    exact bits
  split at next
  · rename_i short
    obtain ⟨w,br,done⟩ := bind_read next
    cases done
    obtain ⟨fits,bits⟩ := jal_read (by omega) br
    refine .inr (.inl ⟨beq_iff_eq.mp short,?_⟩)
    rw [word_read ok (live _ (by simp)) fits]
    exact bits
  obtain ⟨_,long,more⟩ := bind_read next
  obtain ⟨⟨a,c⟩,br,done⟩ := bind_read more
  cases done
  obtain ⟨fitA,fitB⟩ := pair_fits br
  refine .inr (.inr ⟨beq_iff_eq.mp (checked long),?_⟩)
  rw [word_read ok (live _ (by simp)) fitA,Nat.add_assoc,
    word_read ok (live _ (by simp)) fitB]
  exact pair_read br

theorem call_image {flags relax gp initial rs out b r}
    (linked : (backend flags relax gp).relocate initial rs = .ok out)
    (file : (image (backend flags relax gp) out).encode = some b)
    (row : r ∈ rs) (kind : r.code = 18 ∨ r.code = 19) :
    ∃ last edits placed,
      padding initial rs last = .ok edits ∧ resize edits initial = .ok placed ∧
      layout out = layout placed ∧ CallResult out b (moveFixup initial edits r) := by
  obtain ⟨last,edits,placed,pads,resized,done⟩ := settled linked
  obtain ⟨input,placement,encoded⟩ := materialized done
  obtain ⟨ws,enc,live⟩ := encoded _ (List.mem_map_of_mem (f := moveFixup initial edits) row)
  refine ⟨_,_,_,pads,resized,placement,?_⟩
  apply call_read (align := if flags % 2 == 1 then 2 else 4) file _ live
  have test : ((moveFixup initial edits r).code == 18 ||
      (moveFixup initial edits r).code == 19) = true := by
    change (r.code == 18 || r.code == 19) = true
    simp [kind]
  rw [encode,ite_eq_left test] at enc
  simpa only [call,targetOK,Fixup.destination,Fixup.winner,Fixup.place,input,placement] using! enc

end LinkReference.RiscV
