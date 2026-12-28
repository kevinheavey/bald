import LinkReferenceAArch64Veneers
import LinkReferenceAArch64RelaxProofs

/-! The loaded immediate keeps the condition and registers. A taken
edge reaches its target directly, via B or via a function entry veneer.
A sequential path reaching the guard passes the complete reservation. -/
namespace LinkReference.AArch64
open Arch LinkObjects LinkPlan Relr.Elf

private def Shaped (vs : List Veneer) : Prop :=
  ∀ v ∈ vs, ∃ size, v.toIsland = island size v.guarded v.jump

private theorem batch_shape {short rs : List Fixup} {j vs next more}
    (ok : rs.foldlM (reserve short) (j,vs) = .ok (next,more)) (old : Shaped vs) : Shaped more := by
  induction rs generalizing j vs with
  | nil =>
    simp at ok
    obtain ⟨rfl,rfl⟩ := ok
    exact old
  | cons r rs ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨⟨j',vs'⟩,step,last⟩ := bind_read ok
    obtain ⟨⟨_,a⟩,alloc,done⟩ := bind_read step
    cases done
    apply ih last
    intro v mem
    rcases List.mem_cons.mp mem with rfl | mem
    · change ∃ size, a = island size a.guarded a.jump
      unfold allocate at alloc
      split at alloc
      case h_2 => cases alloc
      obtain ⟨_,_,next⟩ := bind_read alloc
      split at next
      · rename_i prior found
        cases next
        exact old _ (List.mem_of_find?_eq_some found)
      obtain ⟨_,_,last⟩ := bind_read next
      split at last
      · obtain ⟨_,_,done⟩ := bind_read last
        cases done
        exact ⟨_,rfl⟩
      cases last
      exact ⟨_,rfl⟩
    exact old v mem

private theorem settled_shape {paths short rs j vs out last}
    (ok : settle paths short rs j vs = .ok (out,last)) (old : Shaped vs) : Shaped last := by
  induction rs,j,vs using settle.induct with
  | case1 rs j vs work done =>
    rw [settle,dite_eq_left done] at ok
    rw [(completed ok).1]
    exact old
  | case2 rs j vs work more ih =>
    rw [settle,dite_eq_right more] at ok
    obtain ⟨⟨k,ws⟩,batch,last⟩ := bind_read ok
    exact ih _ _ last (batch_shape batch old)

def Guard (j : Job) (b : ByteArray) (owner : Nat) (a : Island) : Prop :=
  let w := number b ((atId (layout j) owner).file + a.first) 4
  a.first < a.offset ∧ w / 67108864 = 5 ∧ (a.first : Int) + branchDelta w = a.stop

private theorem reach (pc dest : Int) : pc + (dest - pc) = dest := by
  rw [Int.add_comm,Int.sub_add_cancel]

theorem guard_read {arch j b owner a}
    (file : (image arch j).encode = some b)
    (shape : ∃ size, a = island size true a.jump)
    (live : ∀ s ∈ a.guards owner, s ∈ sites j.source (oracle j.source.input)) :
    Guard j b owner a := by
  have hasGuard : a.guarded = true := by
    obtain ⟨n,h⟩ := shape
    exact (congrArg Island.guarded h)
  have geom : a.first < a.offset ∧
      (a.stop = a.first+8 ∨ a.stop = a.first+20 ∨ a.stop = a.first+24) := by
    obtain ⟨n,h⟩ := shape
    generalize a.jump = jump at h
    subst a
    cases jump <;> simp [Island.stop,island] <;> omega
  have row := live (word owner a.first (0x14000000 + (a.stop-a.first)/4))
    (by simp [Island.guards,Island.guardWord,hasGuard])
  have step : branch 5 ((a.stop : Int) - a.first) =
      .ok (0x14000000 + (a.stop-a.first)/4) ∧ 0x14000000 + (a.stop-a.first)/4 < 2^32 := by
    rcases geom.2 with h|h|h <;>
      rw [h,Nat.add_sub_cancel_left,Int.natCast_add,Int.add_comm,Int.add_sub_cancel] <;> exact ⟨rfl,by decide⟩
  obtain ⟨op,delta⟩ := branch_read step.1
  have read := word_read file row step.2
  refine ⟨geom.1,?_,?_⟩
  · rw [read,op]
  · rw [read,delta,reach]

/-- Each guarded ordinary transfer reaches the callee directly or
lands on a body with a branch around it in the published image. -/
theorem guarded_image {initial rs j b r}
    (linked : backend.relocate initial rs = .ok j ∨ Relax.backend.relocate initial rs = .ok j)
    (file : (image backend j).encode = some b)
    (row : r ∈ rs) (kind : r.code = 282 ∨ r.code = 283) (enabled : r.relax = true)
    (taken : fallthrough r j = false) :
    let addr := (r.place j : Int) + branchDelta (number b (r.file j) 4)
    addr = r.destination j ∨ ∃ a : Island, Guard j b r.owner a ∧
      addr = ((atId (layout j) r.owner).address : Int) + a.offset := by
  obtain ⟨_,_,_,vs,ws,position,input,placement,enc,live⟩ :=
    Relax.independent linked row (by rcases kind with h|h <;> simp [h])
  have test : (r.code == 282 || r.code == 283) = true := by simp [kind]
  rw [encode,ite_eq_left test] at enc
  have plan : transferPlan j (stub vs r) r = .ok ws := by
    simpa only [transferPlan,fallthrough,Fixup.winner,Fixup.destination,Fixup.place,input,placement]
      using! enc
  dsimp only
  obtain ⟨_,_,next⟩ := bind_read plan
  simp only [taken,Bool.false_eq_true,ite_false] at next
  obtain ⟨_,_,step⟩ := bind_read next
  cases found : stub vs r with
  | none =>
    rw [found] at step
    obtain ⟨_,br,done⟩ := bind_read step
    cases done
    have read := (branch_site file br (live _ (by simp))).2
    exact .inl (by rw [read,reach])
  | some v =>
    rw [found] at step
    obtain ⟨_,_,step⟩ := bind_read step
    obtain ⟨_,check,next⟩ := bind_read step
    obtain ⟨_,br,done⟩ := bind_read next
    cases done
    have read := (branch_site file br (live _ (by simp))).2
    have guarded : v.guarded = true := by simpa [enabled] using checked check
    obtain ⟨⟨_,pass⟩,_⟩ := extended position
    have shape := settled_shape pass (by simp [Shaped]) v (List.mem_of_find?_eq_some found)
    rw [guarded] at shape
    exact .inr ⟨v.toIsland,guard_read file shape (fun _ mem => live _ (by simp [mem])),
      by rw [read,reach,Int.natCast_add]⟩

private theorem small_read {r : Fixup} {w delta}
    (kind : r.code = 279 ∨ r.code = 280) (fits : r.original < 2^32)
    (ok : small r.code r.original delta = .ok w) :
    w < 2^32 ∧ w % 32 = r.original % 32 ∧
    w / (32*2^bits r.code) = r.original / (32*2^bits r.code) ∧
    scaledDelta w (bits r.code) = delta := by
  have len : bits r.code = 14 ∨ bits r.code = 19 := by unfold bits; split <;> simp
  have enc : scaled r.original (bits r.code) delta = .ok w := by
    rcases kind with h|h <;> simp [small,h] at ok <;>
      obtain ⟨_,_,rest⟩ := bind_read ok <;> simpa [bits,h] using rest
  have read := scaled_read len enc
  refine ⟨?_,read⟩
  have op := read.2.1
  -- The mask divides the word range, so the high field alone bounds w.
  have bound {mask : Nat} (high : w / mask = r.original / mask)
      (pos : 0 < mask) (count : Nat) (size : 2^32 = count * mask) : w < 2^32 := by
    rw [size,← Nat.div_lt_iff_lt_mul pos,high,Nat.div_lt_iff_lt_mul pos,← size]
    exact fits
  rcases len with h|h <;> rw [h] at op
  · exact bound op (by decide) (2^13) rfl
  · exact bound op (by decide) (2^8) rfl

def ConditionalReaches (j : Job) (b : ByteArray) (r : Fixup) : Prop :=
  let w := number b (r.file j) 4
  let addr := (r.place j : Int) + scaledDelta w (bits r.code)
  let base := atId (layout j) r.owner
  let mask := 32*2^bits r.code
  w % 32 = r.original % 32 ∧ w / mask = r.original / mask ∧
  (addr = r.destination j ∨ r.relax ∧
    ∃ a : Island, addr = (base.address : Int) + ↑a.offset ∧ Guard j b r.owner a ∧
      if a.jump then
        let op := number b (base.file + a.offset) 4
        op / 67108864 = 5 ∧ addr + branchDelta op = r.destination j
      else permitsIP0 j r ∧ number b (base.file + a.offset) 4 = 0x58000050 ∧
        number b (base.file + (a.offset+4)) 4 = 0xd61f0200 ∧
        (number b (base.file + (a.offset+8)) 8 : Int) = r.destination j)

private theorem conditional_read {arch j b r vs ws}
    (file : (image arch j).encode = some b) (shape : Shaped vs)
    (kind : r.code = 279 ∨ r.code = 280) (fits : r.original < 2^32)
    (enc : conditionalPlan j (stub vs r) r = .ok ws)
    (live : ∀ s ∈ ws, s ∈ sites j.source (oracle j.source.input)) :
    ConditionalReaches j b r := by
  obtain ⟨_,_,rest⟩ := bind_read enc
  obtain ⟨_,bounds,next⟩ := bind_read rest
  have valid := of_decide_eq_true (checked bounds)
  unfold ConditionalReaches
  dsimp only
  cases h : stub vs r with
  | none =>
    rw [h] at next
    obtain ⟨w,ok,done⟩ := bind_read next
    cases done
    obtain ⟨lt,lo,hi,d⟩ := small_read kind fits ok
    rw [Fixup.file,word_read file (live _ (by simp)) lt]
    exact ⟨lo,hi,.inl (by rw [d,reach])⟩
  | some v =>
    rw [h] at next
    obtain ⟨_,enabled,more⟩ := bind_read next
    obtain ⟨ext,guarded⟩ := (Bool.and_eq_true _ _).mp (checked enabled)
    have spec := shape v (List.mem_of_find?_eq_some h)
    rw [guarded] at spec
    obtain ⟨w,ok,path⟩ := bind_read more
    obtain ⟨lt,lo,hi,d⟩ := small_read kind fits ok
    by_cases jump : v.jump = true
    · rw [ite_eq_left jump] at path
      obtain ⟨op,br,done⟩ := bind_read path
      cases done
      obtain ⟨opcode,delta⟩ := branch_read br
      have fitsOp : op < 2^32 := by omega
      rw [Fixup.file,word_read file (live _ (by simp)) lt]
      refine ⟨lo,hi,.inr ⟨ext,v.toIsland,by rw [d,reach,Int.natCast_add],?_,?_⟩⟩
      · exact guard_read file spec (fun _ mem => live _ (by simp [mem]))
      rw [ite_eq_left jump,word_read file (live _ (by simp)) fitsOp]
      exact ⟨opcode,by rw [d,delta,reach,reach]⟩
    rw [ite_eq_right jump] at path
    obtain ⟨_,ip,done⟩ := bind_read path
    cases done
    rw [Fixup.file,word_read file (live _ (by simp)) lt]
    refine ⟨lo,hi,.inr ⟨ext,v.toIsland,by rw [d,reach,Int.natCast_add],?_,?_⟩⟩
    · exact guard_read file spec (fun _ mem => live _ (by simp [mem]))
    rw [ite_eq_right jump]
    refine ⟨checked ip,?_,?_,?_⟩
    · exact word_read file (live _ (by simp [veneerWords])) (by decide)
    · exact word_read file (live _ (by simp [veneerWords])) (by decide)
    · rw [literal64_read file (live _ (by simp [veneerWords])) valid,Int.toNat_of_nonneg valid.1]

private theorem from_fields {arch out b k rs placed vs r ws}
    (file : (image arch out).encode = some b)
    (position : extend rs k rs = .ok (placed,vs))
    (input : out.source.input = placed.source.input) (placement : layout out = layout placed)
    (kind : r.code = 279 ∨ r.code = 280) (fits : r.original < 2^32)
    (enc : encode placed vs r = .ok ws)
    (live : ∀ s ∈ ws, s ∈ sites out.source (oracle out.source.input)) :
    ConditionalReaches out b r := by
  obtain ⟨⟨_,pass⟩,_⟩ := extended position
  apply conditional_read file (settled_shape pass (by simp [Shaped])) kind fits _ live
  have long : ¬(r.code == 282 || r.code == 283) = true := by rcases kind with h|h <;> simp [h]
  have short : (r.code == 279 || r.code == 280) = true := by simp [kind]
  rw [encode,ite_eq_right long,ite_eq_left short] at enc
  simpa only [conditionalPlan,permitsIP0,Fixup.winner,Fixup.destination,Fixup.place,input,placement]
    using! enc

theorem conditional_image {initial rs out b r}
    (linked : backend.relocate initial rs = .ok out) (file : (image backend out).encode = some b)
    (row : r ∈ rs) (kind : r.code = 279 ∨ r.code = 280) (fits : r.original < 2^32) :
    ConditionalReaches out b r := by
  obtain ⟨_,_,_,_,_,position,input,placement,enc,live⟩ :=
    Relax.independent (.inl linked) row (by rcases kind with h|h <;> simp [h])
  exact from_fields file position input placement kind fits enc live

namespace Relax

theorem conditional_image {initial rs out b r}
    (linked : backend.relocate initial rs = .ok out) (file : (image backend out).encode = some b)
    (row : r ∈ rs) (kind : r.code = 279 ∨ r.code = 280) (fits : r.original < 2^32) :
    ConditionalReaches out b r := by
  obtain ⟨_,_,_,_,_,position,input,placement,enc,live⟩ :=
    Relax.independent (.inr linked) row (by rcases kind with h|h <;> simp [h])
  exact from_fields file position input placement kind fits enc live

end Relax
end LinkReference.AArch64
