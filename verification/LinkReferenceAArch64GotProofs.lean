import LinkReferenceArchOutput
import LinkReferenceArchGotProofs

/-! Decode AArch64 table-relative data and the complete displacement
of an LD64_GOTOFF_LO15 or LD64_GOTPAGE_LO15 slot load. -/
namespace LinkReference.AArch64
open Arch LinkObjects LinkPlan Relr.Elf

theorem gotLoad_read {inst addr base w} (ok : gotLoad inst addr base = .ok w) :
    w / 4194304 = inst / 4194304 ∧ w % 1024 = inst % 1024 ∧
    base + (w / 1024 % 4096) * 8 = addr := by
  obtain ⟨_,bounds,done⟩ := bind_read ok
  cases done
  have fits := checked bounds
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at fits
  simp only [Nat.reducePow]
  omega

/-- The effective address recovered from the instruction locates
the very field which carries this key's final symbol address. -/
theorem gotLoad_image {arch j b r w} (ok : (image arch j).encode = some b)
    (kind : r.code = 310 ∨ r.code = 313) (fits : r.original < 2^32)
    (enc : gotInstruction j r = .ok w)
    (live : word r.owner r.offset w ∈ sites j.source (oracle j.source.input)) :
    let x := number b (r.file j) 4
    let base := atId (layout j) (Got.owner j)
    let origin := if r.code == 310 then base.address else base.address / 4096 * 4096
    x / 4194304 = r.original / 4194304 ∧ x % 1024 = r.original % 1024 ∧
    ∃ k off, r.key = some k ∧ off % 8 = 0 ∧
      origin + (x / 1024 % 4096) * 8 = base.address + off ∧
      number b (base.file + off) 8 =
        ((LinkResolve.lookup j.source.input k).map (target (layout j))).getD 0 := by
  obtain ⟨addr,slot,rest⟩ := bind_read enc
  obtain ⟨k,key,found⟩ := bind_read slot
  obtain ⟨off,aligned,atOff,value⟩ := Got.read ok found
  have name : r.key = some k := by
    unfold Fixup.gotKey at key
    split at key
    · cases key
      assumption
    · cases key
  obtain ⟨_,_,more⟩ := bind_read rest
  let table := (atId (layout j) (Got.owner j)).address
  have load : gotLoad r.original addr (if r.code == 310 then table else table/4096*4096) = .ok w := by
    rcases kind with h|h <;> rw [h] at more ⊢ <;>
      obtain ⟨_,_,done⟩ := bind_read more <;> exact done
  obtain ⟨op,regs,decoded⟩ := gotLoad_read load
  have small : w < 2^32 := by omega
  dsimp only [Fixup.file]
  rw [word_read ok live small]
  exact ⟨op,regs,k,off,name,aligned,decoded.trans atOff,value⟩

theorem gotRelative_read {arch j b r ws} (ok : (image arch j).encode = some b)
    (kind : r.code = 307 ∨ r.code = 308) (enc : gotRelative j r (layout j) = .ok ws)
    (live : ∀ s ∈ ws, s ∈ sites j.source (oracle j.source.input)) :
    let delta := r.destination j - (atId (layout j) (Got.owner j)).address
    if r.code = 307 then number b (r.file j) 8 = (delta % 2^64).toNat
    else LinkLayout.Form.signed.extend (number b (r.file j) 4) = delta := by
  unfold gotRelative at enc
  dsimp only [Fixup.file]
  rcases kind with h|h <;> rw [h] at enc ⊢
  · cases enc
    have row := live _ (List.Mem.head _)
    have field := List.mem_map_of_mem (f := place (layout j) (oracle j.source.input)) row
    have read := LinkLayout.raw_ok (Runtime.Image.correct ok).2.valid field
    simp only [↓reduceIte]
    change number b ((atId (layout j) r.owner).file + r.offset) 8 =
      ((0 + (r.destination j - (atId (layout j) (Got.owner j)).address) - 0) % 2^64).toNat at read
    simpa only [Int.zero_add,Int.sub_zero] using read
  obtain ⟨_,bounds,done⟩ := bind_read enc
  cases done
  have bound := of_decide_eq_true (checked bounds)
  let delta := r.destination j - (atId (layout j) (Got.owner j)).address
  have fits : (delta % 4294967296).toNat < 2^32 := by omega
  simp only [Nat.reduceEqDiff,↓reduceIte]
  rw [word_read ok (live _ (by simp [delta])) fits]
  simp [LinkLayout.Form.extend]
  unfold delta
  split <;> omega

end LinkReference.AArch64
