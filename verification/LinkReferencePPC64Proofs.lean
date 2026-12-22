import LinkReferencePPC64
import LinkReferenceArchOutput
import LinkReferenceAbiTables

/-! Instruction bit fields and ELFv2 entry conventions as observed
in the final little-endian PowerPC64 executable. -/
namespace LinkReference.PPC64
open LinkObjects LinkPlan Arch Relr.Elf

theorem branch_read {code inst delta w} (ok : branch code inst delta = .ok w) :
    w < 2^32 ∧ w / bound code = inst / bound code ∧ w%4 = inst%4 ∧
      branchDelta code w = delta := by
  obtain ⟨_,opcode,step⟩ := bind_read ok
  obtain ⟨_,limit,done⟩ := bind_read step
  cases done
  have op := checked opcode
  have range := checked limit
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at op range
  simp only [branchDelta,bound,beq_iff_eq] at op range ⊢
  split at op <;> rename_i h <;> simp [h,signed] at range ⊢ <;> split <;> omega

theorem prefix_read {pc original delta a b} (ok : prefixed pc original delta = .ok (a,b)) :
    a < 2^32 ∧ b < 2^32 ∧ a/262144 = original%2^32/262144 ∧ b/65536 = original/2^32/65536 ∧
      prefixDelta a b = delta := by
  obtain ⟨_,opcode,step⟩ := bind_read ok
  obtain ⟨_,limit,done⟩ := bind_read step
  have op := checked opcode
  have range := of_decide_eq_true (checked limit)
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at op
  simp only [pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at done
  obtain ⟨rfl,rfl⟩ := done
  unfold prefixDelta signed
  split <;> omega

theorem halves_read {v hi lo a b}
    (high : immediate 50 hi v = .ok a) (low : immediate 64 lo v = .ok b) :
    a < 65536 ∧ b < 65536 ∧ b%4 = lo%4 ∧ halves a b true = v := by
  simp [immediate,ds,need,Bind.bind,Except.bind,pure,Except.pure] at high low
  split at high <;> try contradiction
  split at low <;> try contradiction
  simp only [Except.ok.injEq] at high low
  subst a b
  rename_i _ _ highOK _ _ lowOK
  split at highOK <;> try contradiction
  split at lowOK <;> try contradiction
  simp only [halves,↓reduceIte,signed]
  split <;> split <;> omega

/-- The direction, link bit and relative displacement come from the
emitted word. Add the callee's ABI local-entry offset only at the call. -/
theorem branch_image {initial rs out b r}
    (linked : backend.relocate initial rs = .ok out)
    (file : (image backend out).encode = some b)
    (row : r ∈ rs) (kind : control r.code) :
    ∃ extra, skip initial r = .ok extra ∧
      let w := number b (r.file out) 4
      w / bound r.code = r.original / bound r.code ∧ w%4 = r.original%4 ∧
      ↑(r.place out) + branchDelta r.code w = r.destination out + extra := by
  obtain ⟨input,placement,encoded⟩ := materialized linked
  obtain ⟨ws,enc,live⟩ := encoded _ row
  rw [encode,ite_eq_left kind] at enc
  obtain ⟨_,_,step⟩ := bind_read enc
  obtain ⟨extra,entry,step⟩ := bind_read step
  obtain ⟨w,branchOK,done⟩ := bind_read step
  cases done
  obtain ⟨fits,opcode,link,delta⟩ := branch_read branchOK
  refine ⟨extra,entry,?_⟩
  simp only [Fixup.file]
  rw [word_read file (live _ (by simp)) fits]
  refine ⟨opcode,link,?_⟩
  rw [delta]
  simp only [Fixup.destination,Fixup.winner,Fixup.place,input,placement]
  omega

theorem prefix_image {initial rs out b r}
    (linked : backend.relocate initial rs = .ok out)
    (file : (image backend out).encode = some b)
    (row : r ∈ rs) (kind : r.code = 132) :
    let a := number b (r.file out) 4
    let c := number b (r.file out+4) 4
    a/262144 = r.original%2^32/262144 ∧ c/65536 = r.original/2^32/65536 ∧
      ↑(r.place out) + prefixDelta a c = r.destination out := by
  obtain ⟨input,placement,encoded⟩ := materialized linked
  obtain ⟨ws,enc,live⟩ := encoded _ row
  have direct : ¬control r.code := by rw [kind]; decide
  rw [encode,ite_eq_right direct,ite_eq_left (beq_iff_eq.mpr kind)] at enc
  obtain ⟨⟨a,c⟩,pair,done⟩ := bind_read enc
  cases done
  obtain ⟨fitA,fitC,hi,lo,delta⟩ := prefix_read pair
  simp only [Fixup.file]
  rw [word_read file (live _ (by simp)) fitA,Nat.add_assoc,
    word_read file (live _ (by simp)) fitC]
  refine ⟨hi,lo,?_⟩
  rw [delta]
  simp only [Fixup.destination,Fixup.winner,Fixup.place,input,placement]
  omega

theorem entry_byte {j b i} {s : Symbol} (file : (image backend j).encode = some b)
    (row : (outputTables j).symbols[i]? = some s) (func : s.info%16 = 2)
    (name : s.name ∈ (outputTables j).names) (clean : 0 ∉ s.name) :
    number b ((outputTables j).symoff+i*24+5) 1 = s.other + entryBits j (slots j) s := by
  have disk := Runtime.Image.correct file
  have cells : Present b ((outputTables j).abi j 21).cells := (Present.append disk.1.2).2
  have space : (outputTables j).shoff ≤ b.size := by rw [disk.1.1]; exact Nat.le_add_right ..
  have read := (OutputTables.abi_symbol _ j 21 cells space row (.inl name) clean).2
  simpa [withEntry,func] using read

end LinkReference.PPC64
