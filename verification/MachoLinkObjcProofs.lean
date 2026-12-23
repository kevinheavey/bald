import MachoLinkProofs

/-! What the stubs for Objective-C's selectors do in a running program. -/
namespace MachoLink
open CoreLink

namespace Output
variable {x : Output} {b : ByteArray} {v : View} {c : Runtime.Contents} {es : List Effect} {rows : List Rule × Nat}

/-- dyld changes nothing in a segment that cannot be written. -/
theorem constant_exact (h : MachoLink.Facts b v) (l : Loader) {s : Segment} (hs : s ∈ v.segments.toList)
    (fixed : s.region.write = false) {a n p : Nat} (at_ : s.region.position a n = some p) {k : Nat} (lt : k < n) :
    l.memory b v [] (a+k) = b.get! (p+k) := by
  unfold Region.position at at_
  split at at_
  case isFalse => cases at_
  case isTrue inside =>
    cases at_
    have within : s.region.address ≤ a+k ∧ a+k < s.region.address+s.region.size := by
      have := (h.fits s hs).1; omega
    rw [MachoLink.byte_exact l (by simp [MachoLink.Calls])]
    · unfold View.mapped
      rw [position_exact h hs within]
      unfold Region.position
      rw [ite_eq_left (by omega)]
      simp only
      congr 1
      omega
    · intro q hq
      obtain ⟨t,ht,write,holds⟩ := h.writable q hq
      apply Classical.byContradiction
      intro near
      have same : s = t := by
        refine segment_unique h hs ht within ?_
        unfold Region.position at holds
        split at holds
        · have := (h.fits t ht).1; omega
        · cases holds
      rw [same,write] at fixed
      cases fixed

/-- **A call of `_objc_msgSend$SELECTOR` sends that message.** The stub that the call reaches
loads a reference, which holds the run-time address of the selector's name, and then jumps to the
dispatcher: directly, or to the address in a cell, which is the dispatcher's. -/
theorem message_exact {ms : List Message} (H : x.Facts b v c es rows) (ok : x.effects = .ok es) (h : MachoLink.Facts b v)
    (D : x.Dispatches b v ms x.dispatcher (references ms)) (l : Loader) {m : Message} (mem : m ∈ ms) :
    x.address (.global s!"_objc_msgSend${m.selector}") = some m.stub ∧
    (∃ at_ jump, x.dispatcher = some jump ∧ Objc.dispatch b x.job.arch m.stub at_ = some (m.reference,jump) ∧
      ∀ a, jump = .cell a → (l.memory b v []).read a 8 = match (x.resolve (x.job.resolved.named Objc.dispatcher)).map Reloc.Resolved.home with
        | some (.constant n) => (n%2^64).toNat
        | _ => x.held l (x.job.resolved.named Objc.dispatcher) 0) ∧
    (l.memory b v []).read m.reference 8 = (m.text+l.slide)%2^64 ∧
    ∀ k ≤ (plain m.selector).size, l.memory b v [] (m.text+k) = ((plain m.selector).push 0).get! k := by
  have S := D.sends m mem
  refine ⟨S.named,?_,?_,?_⟩
  · obtain ⟨at_,_,j,hj,runs⟩ := S.code
    refine ⟨at_,j,hj,runs,?_⟩
    rintro a rfl
    refine cell_exact H ok h l (D.cell a ?_)
    rw [show x.dispatcher = some (.cell a) from hj]
    rfl
  · have there : ∀ p : Pointer, (p ∈ v.pointers.toList ∧ (references ms).contains p.address = true) ↔
        ∃ r t, (references ms)[r]? = some t ∧ ({ address := r, word := .rebase t } : Pointer) = p := by
      intro p
      rw [← List.mem_filter (p := fun p : Pointer => (references ms).contains p.address),
        ← (List.mergeSort_perm (v.pointers.toList.filter _) _).mem_iff]
      refine (iff_of_eq (congrArg (p ∈ ·) D.pointers)).trans ?_
      unfold Pointer.sorted
      rw [(List.mergeSort_perm _ _).mem_iff,List.mem_map]
      constructor
      · rintro ⟨⟨r,t⟩,ht,eq⟩
        exact ⟨r,t,Std.HashMap.mem_toList_iff_getElem?_eq_some.mp ht,eq⟩
      · rintro ⟨r,t,ht,eq⟩
        exact ⟨(r,t),Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr ht,eq⟩
    have here := (there { address := m.reference, word := .rebase m.text }).mpr ⟨_,_,S.known,rfl⟩
    rw [MachoLink.pointer_exact h l (by simp [MachoLink.Calls]) here.1 rfl (by simp [Stage.rank])]
    · simp
    · intro q hq same lt
      obtain ⟨r,t,_,rfl⟩ := (there q).mp ⟨hq,same ▸ here.2⟩
      simp [Stage.rank] at lt
  · obtain ⟨s,hs,fixed,at_,position,same⟩ := S.text
    generalize plain m.selector = name at *
    intro k le
    rw [constant_exact h l hs fixed position (k := k) (by omega)]
    have bound : at_+(name.size+1) ≤ b.size := by
      have := (h.fits s hs).2.1
      have position : s.region.position m.text (name.size+1) = some at_ := position
      unfold Region.position at position
      split at position
      · cases position; omega
      · cases position
    have same := congrArg (·[k]?) same
    have low : at_+k < b.data.size := by have : b.data.size = b.size := rfl; omega
    have small : k < (name.push 0).data.size := by
      have : (name.push 0).data.size = name.size+1 := Array.size_push ..
      omega
    simp only [ByteArray.data_extract] at same
    rw [Array.getElem?_extract] at same
    simp only [ByteArray.get!]
    rw [getElem!_pos b.data _ low,getElem!_pos (name.push 0).data _ small]
    rw [Array.getElem?_eq_getElem small] at same
    split at same
    · rw [Array.getElem?_eq_getElem low] at same
      exact Option.some.inj same
    · cases same

end Output
end MachoLink
