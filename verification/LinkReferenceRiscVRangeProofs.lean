import LinkReferenceRiscVRange
import LinkReferenceRiscVControlProofs

/-! Control-flow and byte-level properties of RV64 extended transfers. -/
namespace LinkReference.RiscV
open Arch LinkObjects LinkPlan Relr.Elf

namespace Far

theorem aligned (pc : Nat) :
    4 ≤ slot pc ∧ slot pc + 8 ≤ 20 ∧ (pc + slot pc) % 8 = 0 := by
  have := needed_exact (pc+4) 8 (by decide)
  unfold slot
  omega

private theorem relative {a b x : Nat} (lo : 4 ≤ x) (hi : x + 8 ≤ 20)
    (high : a / 4096 = 0) (low : b / 1048576 = 4096 + x - 20) :
    pairDelta a b = (x : Int) - 20 := by
  unfold pairDelta
  rw [high,low]
  dsimp only
  split <;> split <;> omega

theorem sequence (pc temp rd : Nat) (t : temp < 32) (d : rd < 32) :
    jalDelta 0x0140006f = 20 ∧
    head temp % 128 = 0x17 ∧ head temp / 128 = temp ∧
    load temp (slot pc) % 1048576 = 0x3003 + temp*32896 ∧
    ↑(pc + 20) + pairDelta (head temp) (load temp (slot pc)) = ↑(pc + slot pc) ∧
    jump temp rd / 32768 = temp ∧ jump temp rd % 32768 = 0x67 + rd*128 := by
  obtain ⟨lo,hi,_⟩ := aligned pc
  have high : head temp / 4096 = 0 := by unfold head; omega
  have low : load temp (slot pc) / 1048576 = 4096 + slot pc - 20 := by unfold load; omega
  refine ⟨by decide,?_,?_,?_,?_,?_,?_⟩
  · unfold head
    omega
  · unfold head
    omega
  · unfold load
    omega
  · rw [relative lo hi high low]
    omega
  · unfold jump
    omega
  · unfold jump
    omega

/-- Read back all four instructions and the aligned eight-byte target
from the same ELF file, including a possible nonzero symbol addend. -/
theorem emitted {arch align j b r ws} (ok : (image arch j).encode = some b)
    (enc : emit align j r (layout j) = .ok ws)
    (live : ∀ s ∈ ws, s ∈ sites j.source (oracle j.source.input)) :
    let temp := r.original / 32
    let rd := r.original % 32
    let ptr := slot (r.place j)
    let pc := r.file j
    0 < temp ∧ temp < 32 ∧
      number b pc 4 = 0x0140006f ∧ number b (pc+ptr) 8 = (r.destination j).toNat ∧
      number b (pc+20) 4 = head temp ∧ number b (pc+24) 4 = load temp ptr ∧
      number b (pc+28) 4 = jump temp rd := by
  obtain ⟨_,test,done⟩ := bind_read enc
  have fields := checked test
  simp only [Bool.and_eq_true,decide_eq_true_eq] at fields
  obtain ⟨⟨⟨⟨⟨_,pos⟩,reg⟩,_⟩,fits⟩,_⟩ := fields
  cases done
  obtain ⟨lo,hi,_⟩ := aligned (r.place j)
  dsimp only [Fixup.file]
  simp only [Nat.add_assoc]
  refine ⟨pos,reg,?_,literal64_read ok (live _ (by simp)) fits,?_,?_,?_⟩
  · exact word_read ok (live _ (by simp)) (by decide)
  · apply word_read ok (live _ (by simp))
    unfold head
    omega
  · apply word_read ok (live _ (by simp))
    unfold load
    omega
  · apply word_read ok (live _ (by simp))
    unfold jump
    omega

end Far

namespace Expand

theorem full_test (inst : Nat) (form : inst / 8192 = 6 ∨ inst / 8192 = 7) :
    full inst % 128 = 0x63 ∧ full inst / 4096 % 8 = inst / 8192 - 6 ∧
    full inst / 32768 % 32 = 8 + inst / 128 % 8 ∧ full inst / 1048576 % 32 = 0 := by
  unfold full
  omega

theorem inverse_branch {inst delta w} (enc : branch (invert inst 4096) delta = .ok w) :
    w % 128 = 0x63 ∧ w / 8192 % 4096 = inst / 8192 % 4096 ∧
    w / 4096 % 2 + inst / 4096 % 2 = 1 ∧ branchDelta w = delta := by
  obtain ⟨op,fields,dest⟩ := branch_read enc
  refine ⟨op,?_,?_,dest⟩ <;> unfold invert at fields <;> split at fields <;>
    rename_i bit <;> simp only [beq_iff_eq] at bit <;> omega

theorem inverse_cb {inst delta w} (enc : cb (invert inst 8192) delta = .ok w) :
    w / 8192 + inst / 8192 = 13 ∧ w / 128 % 8 = inst / 128 % 8 ∧ cbDelta w = delta := by
  obtain ⟨op,fields,dest⟩ := cb_read enc
  obtain ⟨_,test,_⟩ := bind_read enc
  have form := checked test
  simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at form
  unfold invert at fields form op
  split at op <;> rename_i bit <;> simp [bit] at fields form <;>
    simp only [beq_iff_eq] at bit <;> exact ⟨by omega,by omega,dest⟩

/-- A guarded jump reaches its body in either direction. Even
after moving the target or the source, each new tail has at least
256 KiB less to cover. -/
theorem relay_progress {pc dest cut size owner : Nat} (step : Relay.advances pc dest cut size) :
    let move := (Arch.Interior.Gap.mk owner cut size).move owner
    reachable ((cut + 4 : Nat) - (move pc : Int)) ∧
      ((move dest : Int) - (cut + 4 : Nat)).natAbs + 2^18 ≤ ((dest : Int) - pc).natAbs := by
  have := of_decide_eq_true step
  simp only [Arch.Interior.Gap.move,beq_self_eq_true,Bool.true_and,decide_eq_true_eq,
    reachable]
  split <;> split <;> omega

private theorem sample_bounds {left right cut : Nat} {forward : Bool}
    (bounds : left ≤ right) (mem : cut ∈ Relay.samples left right forward) :
    left*8 ≤ cut ∧ cut ≤ right*8 ∧ cut % 8 = 0 := by
  obtain ⟨n,ns,rfl⟩ := List.mem_map.mp mem
  have small := of_decide_eq_true (List.mem_filter.mp (List.mem_eraseDups.mp ns)).2
  cases forward <;> simp <;> omega

/-- Each proposed cross-input cut lies inside its host on a packed
boundary, and leaves room to reach the JAL after the guard. Insertion
can change either base, so the planner checks that hop again. -/
theorem relay_cut {pc base size cut : Nat} {forward : Bool}
    (mem : cut ∈ Relay.cuts pc base size forward) :
    0 < cut ∧ cut < size ∧ cut % 8 = 0 ∧
      reachable ((base + cut + 4 : Nat) - (pc : Int)) := by
  cases forward <;> simp only [Relay.cuts,Bool.false_eq_true,ite_false,ite_true] at mem
  all_goals
    split at mem
    · cases mem
    rename_i h
    simp only [Bool.or_eq_true,decide_eq_true_eq,not_or] at h
    have bounds := sample_bounds (Nat.le_of_not_lt h.2) mem
    clear mem
    simp only [reachable,decide_eq_true_eq]
    omega

/-- A relay uses the host input's remapped offset and its actual
load address, independently of the caller's own width changes. -/
theorem relay_target (j out : Job) (edits : List Edit) (r : Fixup) (l : Layout)
    (internal : r.code ≥ localBase) :
    let next := localTransfer (moveFixup j edits r) l
    let host := r.islandOwner.getD r.owner
    branchTarget out next l = ↑(atId l host).address + (shift edits host r.addend.toNat : Int) := by
  simp [localTransfer,branchTarget,unresolvedWeak,Fixup.destination,Fixup.winner,Fixup.key,
    moveFixup,internal]

/-- For a local island the base cancels, even if the layout changes. -/
theorem island_delta (j out : Job) (edits : List Edit) (r : Fixup) (l : Layout)
    (internal : r.code ≥ localBase) (same : r.islandOwner = none) :
    let next := localTransfer (moveFixup j edits r) l
    branchTarget out next l - next.place out l =
      (↑(shift edits r.owner r.addend.toNat) : Int) - shift edits r.owner r.offset := by
  simp [localTransfer,branchTarget,unresolvedWeak,Fixup.destination,Fixup.winner,Fixup.key,
    Fixup.place,moveFixup,internal,same]
  omega

/-- New bytes belong to the original instruction, including any
alignment fill before a call. Its link address is the moved boundary. -/
theorem continuation (c : Change) (cs : List Change)
    (pos : 0 < c.site.width) (room : c.site.width ≤ c.lead + c.transfer.width)
    (apart : ∀ x ∈ cs, x.site.owner = c.site.owner →
      x.site.offset + x.site.width ≤ c.site.offset ∨
      c.site.offset + c.site.width ≤ x.site.offset ∧ 0 < x.site.width) :
    shiftBy (c::cs) c.site.owner (c.site.offset+c.site.width) =
      shiftBy (c::cs) c.site.owner c.site.offset + c.lead + c.transfer.width := by
  let prior := fun (n : Nat) (x : Change) =>
    x.site.owner == c.site.owner && x.site.offset+x.site.width ≤ n
  have same : cs.filter (prior (c.site.offset+c.site.width)) =
      cs.filter (prior c.site.offset) := by
    apply List.filter_congr
    intro x mem
    by_cases h : x.site.owner = c.site.owner
    · have := apart x mem h
      simp [prior,h]
      omega
    simp [prior,beq_eq_false_iff_ne.mpr h]
  change c.site.offset+c.site.width +
    (((c::cs).filter (prior (c.site.offset+c.site.width))).map Change.extra).sum =
    c.site.offset + (((c::cs).filter (prior c.site.offset)).map Change.extra).sum +
      c.lead + c.transfer.width
  have start : prior c.site.offset c = false := by simp [prior,pos]
  have last : prior (c.site.offset+c.site.width) c = true := by simp [prior]
  simp only [List.filter_cons,last,start,ite_true,Bool.false_eq_true,ite_false,same,
    List.map_cons,List.sum_cons,Change.extra]
  omega

/-- No inline edit can change the length of a literal frame range.
A guarded reservation before or after the section translates the two
endpoints by the same amount, even in a mixed plan. -/
theorem fixed_range {p : InputPlan} {f : Frame.Record} (cs : List Change)
    (slots : List Island.Slot) (live : f ∈ p.frames) (order : f.first ≤ f.stop)
    (literal : f.updates.any (·.offset == 12) = false) :
    let move := fun x => Island.move slots f.code (shiftBy (inlineRows p cs) f.code x)
    move f.stop - move f.first = f.stop - f.first := by
  let before := fun (n : Nat) (c : Change) =>
    c.site.owner == f.code && decide (c.site.offset + c.site.width ≤ n)
  have eq : (inlineRows p cs).filter (before f.stop) =
      (inlineRows p cs).filter (before f.first) := by
    apply List.filter_congr
    intro c mem
    have free := (List.mem_filter.mp (List.mem_filter.mp mem).1).2
    simp only [movable,Bool.and_eq_true,bne_iff_ne,Bool.not_eq_true',List.any_eq_false] at free
    have outside := free.2 f live
    by_cases h : c.site.owner = f.code
    · simp [Frame.fixed,literal,h] at outside
      have nz := free.1
      simp [before,h]
      omega
    simp [before,beq_eq_false_iff_ne.mpr h]
  dsimp only [before] at eq
  dsimp only [Island.move,shiftBy]
  rw [eq]
  omega

theorem implicit_edge {move size start delta} (ok : unchanged move size start delta) :
    (↑(move start) : Int) + delta = ↑(move (↑start + delta).toNat) := by
  exact (of_decide_eq_true ok).2.2.symm

end Expand
end LinkReference.RiscV
