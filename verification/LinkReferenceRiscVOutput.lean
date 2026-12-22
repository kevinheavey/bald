import LinkReferenceArchOutput
import LinkReferenceRiscVProgress
import LinkReferenceRiscVProofs
import LinkReferenceRiscVFieldProofs

/-! Relate selected RISC-V call relocations to the opcodes, link
register and signed displacement in the final image, after all edits. -/
namespace LinkReference.RiscV
open LinkObjects LinkPlan Arch Relr.Elf

theorem weak_target {j r} (l : Layout) (weak : unresolvedWeak j r = true) :
    branchTarget j r l - r.place j l = r.addend ∧ r.destination j l = r.addend := by
  have missing := (Bool.and_eq_true _ _ |>.mp weak).2
  simp only [Option.isNone_iff_eq_none] at missing
  simp [branchTarget,weak,Fixup.destination,missing]
  omega

/-- Address materialization can use x0 for a missing weak definition
even when gp relaxation is enabled. The addend must still fit the
signed immediate of the low instruction. -/
theorem weak_base {j r} (l : Layout) (gp : Bool)
    (weak : unresolvedWeak j r) (fits : -2048 ≤ r.addend ∧ r.addend < 2048) :
    baseChoice gp j l (r.destination j l) = some (0,r.addend) := by
  have small : LinkLayout.signed64 r.addend = r.addend := by
    unfold LinkLayout.signed64 LinkLayout.modulus
    split <;> omega
  rw [(weak_target l weak).2]
  simp [baseChoice,small,fits]

theorem resolved_target {j r d} (l : Layout) (found : Fixup.winner r j = some d) :
    branchTarget j r l = ↑(target l d) + r.addend := by
  simp [branchTarget,unresolvedWeak,Fixup.destination,found]

def CallResult (j : Job) (b : ByteArray) (r : Fixup) : Prop :=
  let delta := branchTarget j r - r.place j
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
      last.filterMap (widen initial placed edits) = last ∧
      layout out = layout placed ∧ CallResult out b (moveFixup initial edits r) := by
  obtain ⟨last,edits,placed,pads,resized,stable,done⟩ := settled linked
  obtain ⟨input,placement,encoded⟩ := materialized done
  obtain ⟨ws,enc,live⟩ := encoded _ (List.mem_map_of_mem (f := moveFixup initial edits) row)
  refine ⟨_,_,_,pads,resized,stable,placement,?_⟩
  apply call_read (align := if flags % 2 == 1 then 2 else 4) file _ live
  have test : ((moveFixup initial edits r).code == 18 ||
      (moveFixup initial edits r).code == 19) = true := by
    change (r.code == 18 || r.code == 19) = true
    simp [kind]
  rw [encode,ite_eq_left test] at enc
  simpa only [call,targetOK,branchTarget,unresolvedWeak,Fixup.destination,
    Fixup.winner,Fixup.place,input,placement] using! enc

end LinkReference.RiscV
