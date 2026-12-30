import LinkReferenceFrameStream

/-! What the reference's reader of unwind sections finds through the program headers of a file whose loads keep clear of
each other. This is a fact about the reference alone. -/
open LinkReference LinkReference.Frames Relr.Mapping
namespace FrameMap

/-- Two loads are the same or keep clear of each other. -/
def Clear (h k : Program) : Prop := h = k ∨
  (h.segment.vaddr+h.segment.memsz ≤ k.segment.vaddr ∨ k.segment.vaddr+k.segment.memsz ≤ h.segment.vaddr) ∧
    SeparateFiles h.segment k.segment

/-- What the plan says about the loads of a file. -/
structure Planned (b : ByteArray) : Prop where
  fits : ∀ h ∈ loads b, h.segment.kind = 1 → well b.size h.segment = true
  order : ((loads b).filter (·.segment.kind == 1)).Pairwise fun h k =>
    h.segment.vaddr+h.segment.memsz ≤ k.segment.vaddr ∧ SeparateFiles h.segment k.segment

variable {b : ByteArray}

theorem clear (plan : Planned b) {h k : Program} (hm : h ∈ loads b) (km : k ∈ loads b) (load : h.segment.kind = 1)
    (also : k.segment.kind = 1) : Clear h k := by
  have swap {x y : Program} (c : Clear x y) : Clear y x := c.elim (fun e => .inl e.symm) fun e => .inr ⟨e.1.symm,e.2.swap⟩
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem
    (List.mem_filter.mpr ⟨hm,by simp [load]⟩ : h ∈ (loads b).filter (·.segment.kind == 1))
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem
    (List.mem_filter.mpr ⟨km,by simp [also]⟩ : k ∈ (loads b).filter (·.segment.kind == 1))
  have order := List.pairwise_iff_getElem.mp plan.order
  rcases Nat.lt_trichotomy i j with lt | rfl | gt
  · exact .inr ⟨.inl (order i j hi hj lt).1,(order i j hi hj lt).2⟩
  · exact .inl rfl
  · exact swap (.inr ⟨.inl (order j i hj hi gt).1,(order j i hj hi gt).2⟩)

/-- The reference accepts the load map. -/
theorem accepted (plan : Planned b) : layoutOk (segments b) b.size = true := by
  apply List.all_eq_true.mpr
  intro s hs
  obtain ⟨h,hh,rfl⟩ := List.mem_map.mp hs
  by_cases load : h.segment.kind = 1
  case neg => simp [load]
  simp only [load,bne_self_eq_false,Bool.false_or,Bool.and_eq_true]
  refine ⟨plan.fits h hh load,List.all_eq_true.mpr fun t ht => ?_⟩
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ht
  by_cases also : k.segment.kind = 1
  case neg => simp [also]
  rcases clear plan hh hk load also with rfl | apart
  · simp
  · exact decide_eq_true (.inr (.inr apart))

/-- A read inside a read-only load gives its place in the file and the rest of the load. -/
theorem read_only (plan : Planned b) {h : Program} {p n : Nat} (mem : h ∈ loads b)
    {shared : Bool} (load : h.segment.kind = 1) (flags : h.flags = 4 ∨ shared = true ∧ h.flags = 5) (some_ : 0 < n) (low : h.segment.vaddr ≤ p)
    (inside : p+n ≤ h.segment.vaddr+h.segment.filesz) :
    Stream.readonly b p n shared = .ok ⟨p,h.segment.offset+(p-h.segment.vaddr),h.segment.vaddr+h.segment.filesz-p⟩ := by
  have fit := plan.fits h mem load
  simp only [well,decide_eq_true_eq] at fit
  have here : hit p h.segment = true := by simp only [hit,Nat.lt_min,decide_eq_true_eq]; omega
  have first : (loads b).find? (fun h => hit p h.segment) = some h := by
    cases found : (loads b).find? (fun h => hit p h.segment) with
    | none => exact absurd here (List.find?_eq_none.mp found h mem)
    | some k =>
      have km := List.mem_of_find?_eq_some found
      have kh := List.find?_some found
      simp only [hit,Nat.lt_min,decide_eq_true_eq] at kh
      have kw := plan.fits k km kh.1
      simp only [well,decide_eq_true_eq] at kw
      rcases clear plan km mem kh.1 load with rfl | apart
      · rfl
      · exfalso; have := apart.1; omega
  have at_ : mapRange (segments b) b.size p n = some (h.segment.offset+(p-h.segment.vaddr)) :=
    (certified_iff (accepted plan)).mpr ⟨h.segment,List.mem_map.mpr ⟨h,mem,rfl⟩,load,low,by omega,inside,rfl⟩
  unfold Stream.readonly
  simp only [first,at_]
  rcases flags with flags | ⟨rfl,flags⟩ <;> simp [flags,Relr.Elf.need,pure,Except.pure,bind,Except.bind]


#print axioms read_only
end FrameMap
