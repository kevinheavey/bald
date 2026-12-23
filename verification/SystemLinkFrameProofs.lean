import SystemLinkFrames
import CoreLinkLoop

/-! Copying the unwind records of live code together. They keep their order and
their bytes, except for the distance to the header, which moves. -/
namespace SystemLink.Frames
open Std

private def total (rs : List Record) : Nat := (rs.map Record.size).sum

private theorem store_size (m : Machine) (n v : Nat) : (m.store n v).data.size = n := by
  unfold Machine.store Relr.Elf.Format.encode
  simp only
  split <;> simp [Relr.Elf.digits_length]

private theorem overwrite (src dst : ByteArray) (p : Nat) (size : src.data.size = 4) (fits : p+4 ≤ dst.data.size) :
    (src.copySlice 0 dst p 4).data.size = dst.data.size ∧ ∀ j, j < p ∨ p+4 ≤ j → (src.copySlice 0 dst p 4).data[j]? = dst.data[j]? := by
  have eq : (src.copySlice 0 dst p 4).data = dst.data.extract 0 p ++ src.data.extract 0 (0+4) ++ dst.data.extract (p+min 4 (src.data.size-0)) dst.data.size := rfl
  have whole : dst.data.size = dst.size := rfl
  rw [eq,size]
  refine ⟨by simp [size]; omega,fun j h => ?_⟩
  simp only [Array.getElem?_append,Array.size_append,Array.size_extract,Array.getElem?_extract,size]
  rcases h with h | h
  · rw [ite_eq_left (by omega),ite_eq_left (by omega),ite_eq_left (by omega)]; simp
  · by_cases lt : j < dst.data.size
    · rw [ite_eq_right (by omega),ite_eq_left (by omega)]; congr 1; omega
    · rw [ite_eq_right (by omega),ite_eq_right (by omega),Array.getElem?_eq_none (by omega)]

/-- What the copy holds after the records `done`. -/
private structure Copied (c : Contribution) (done : List Record) (data : ByteArray) (relocs : Array Reloc) : Prop where
  size : data.data.size = total done
  bytes : ∀ before r after, done = before ++ r::after → ∀ j < r.size, r.cie = none ∨ j < 4 ∨ 8 ≤ j →
    data.data[total before+j]? = c.data.data[r.start+j]?
  relocs : ∀ q, q ∈ relocs ↔ ∃ before r after, done = before ++ r::after ∧ ∃ x ∈ r.relocs, q = {x with offset := x.offset-r.start+total before}

private theorem copied_step {c : Contribution} {done : List Record} {data next : ByteArray} {relocs : Array Reloc} {r : Record}
    (h : Copied c done data relocs) (size : next.data.size = total done+r.size)
    (old : ∀ j < total done, next.data[j]? = data.data[j]?)
    (new : ∀ j < r.size, r.cie = none ∨ j < 4 ∨ 8 ≤ j → next.data[total done+j]? = c.data.data[r.start+j]?) :
    Copied c (done++[r]) next (relocs ++ r.relocs.map fun x => {x with offset := x.offset-r.start+data.size}) := by
  have here : data.size = total done := h.size
  refine ⟨by simpa [total] using size,fun before q after eq j lt out => ?_,fun q => ?_⟩
  · rcases CoreLink.snoc_split eq with ⟨rfl,rfl,rfl⟩ | ⟨rest,eq⟩
    · exact new j lt out
    · have small : total before+j < total done := by rw [eq]; simp only [total,List.map_append,List.sum_append,List.map_cons,List.sum_cons]; omega
      rw [old _ small]
      exact h.bytes before q rest eq j lt out
  · rw [Array.mem_append,h.relocs,here]
    constructor
    · rintro (⟨before,p,after,eq,x⟩ | mem)
      · exact ⟨before,p,after++[r],by simp [eq],x⟩
      · obtain ⟨x,hx,rfl⟩ := Array.mem_map.mp mem
        exact ⟨done,r,[],rfl,x,hx,rfl⟩
    · rintro ⟨before,p,after,eq,x,hx,rfl⟩
      rcases CoreLink.snoc_split eq with ⟨rfl,rfl,rfl⟩ | ⟨rest,eq⟩
      · exact .inr (Array.mem_map.mpr ⟨x,hx,rfl⟩)
      · exact .inl ⟨before,p,rest,eq,x,hx,rfl⟩

/-- The records that stay follow one another without a gap, in their old order.
Their bytes are the same, except for the distance to the header, and their
relocations move with them. -/
theorem rebuild_exact (c : Contribution) (rs : Array Record) (keep : Record → Bool) (m : Machine) (fits : ∀ r ∈ rs, within c r = true) :
    let kept := (rs.filter (stays rs keep)).toList
    let d := rebuild c rs keep m
    d.size = total kept ∧ d.data.size = total kept ∧
      ∀ before r after, kept = before ++ r::after →
        (∀ j < r.size, r.cie = none ∨ j < 4 ∨ 8 ≤ j → d.data.data[total before+j]? = c.data.data[r.start+j]?) ∧
        ∀ x ∈ r.relocs, {x with offset := x.offset-r.start+total before} ∈ d.relocs := by
  intro kept d
  suffices h : Copied c kept d.data d.relocs ∧ d.size = d.data.size by
    refine ⟨h.2.trans h.1.size,h.1.size,fun before r after eq => ⟨h.1.bytes before r after eq,fun x hx => ?_⟩⟩
    exact (h.1.relocs _).mpr ⟨before,r,after,eq,x,hx,rfl⟩
  have shape : ∃ p : ByteArray × Array Reloc × List (Nat × Nat), Copied c kept p.1 p.2.1 ∧ d.data = p.1 ∧ d.relocs = p.2.1 ∧ d.size = p.1.size := by
    unfold d rebuild
    simp only [← Array.forIn_toList,Id.run_bind,Id.run_pure]
    refine ⟨_,?_,rfl,rfl,rfl⟩
    apply CoreLink.loop_run (P := fun done (p : ByteArray × Array Reloc × List (Nat × Nat)) => Copied c done p.1 p.2.1)
    · exact ⟨rfl,by simp,by simp⟩
    intro done r after p split h
    have mem : r ∈ rs := by
      have : r ∈ kept := by rw [split]; simp
      exact (Array.mem_filter.mp (Array.mem_toList_iff.mp this)).1
    have fit := fits r mem
    simp only [within,Bool.and_eq_true,decide_eq_true_eq] at fit
    have whole : c.data.data.size = c.data.size := rfl
    have here : p.1.size = total done := h.size
    have joined : (p.1 ++ c.data.extract r.start (r.start+r.size)).data.size = total done+r.size := by
      rw [ByteArray.data_append,Array.size_append,h.size,ByteArray.data_extract,Array.size_extract]; omega
    have front : ∀ j < total done, (p.1 ++ c.data.extract r.start (r.start+r.size)).data[j]? = p.1.data[j]? := fun j lt => by
      rw [ByteArray.data_append,Array.getElem?_append_left (by rw [h.size]; exact lt)]
    have back : ∀ j < r.size, (p.1 ++ c.data.extract r.start (r.start+r.size)).data[total done+j]? = c.data.data[r.start+j]? := fun j lt => by
      rw [ByteArray.data_append,Array.getElem?_append_right (by rw [h.size]; omega),h.size,Nat.add_sub_cancel_left,
        ByteArray.data_extract,Array.getElem?_extract,ite_eq_left (by omega)]
    cases hc : r.cie with
    | none => exact ⟨_,rfl,copied_step h joined front fun j lt _ => back j lt⟩
    | some at_ =>
      obtain ⟨s,same⟩ := overwrite (m.store 4 (p.1.size+4-(p.2.2.lookup at_).getD 0)) (p.1 ++ c.data.extract r.start (r.start+r.size)) (p.1.size+4)
        (store_size _ _ _) (by rw [joined,here]; omega)
      refine ⟨_,rfl,copied_step h (s.trans joined) (fun j lt => (same j (.inl (by omega))).trans (front j lt)) fun j lt out => ?_⟩
      rw [hc] at out
      exact (same _ (by rw [here]; rcases out with o | o | o
                        · cases o
                        · exact .inl (by omega)
                        · exact .inr (by omega))).trans (back j lt)
  obtain ⟨p,h,a,b,e⟩ := shape
  exact ⟨by rw [a,b]; exact h,by rw [e,a]⟩

end SystemLink.Frames
