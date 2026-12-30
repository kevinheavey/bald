import ImageStageProofs
import SystemLinkOpened

/-! A room of the layout is in the file as a whole, and the loader brings it to its address: what the readers of tables ask for (`Fits`). -/
namespace SystemLink.Stages
open SystemLink.Meaning Relr LayoutImage
variable {q : Setting} {rooms : Array LayoutRoom} {i : LayoutImage} {lead : List (Nat × Nat)}

/-- **The bytes of a room that isn't just zeros.** -/
theorem room_mapped {size : Nat} (h : ∀ c ∈ i.parts q rooms lead, c.2 = true) (whole : i.finish ≤ size) (small : size ≤ Mapping.limit)
    (words : ∀ x ∈ i.headers, x.1.offset < 2^64) {r : LayoutRoom} {p : Place} (mem : (r,p) ∈ i.solid rooms) (filled : r.zero = false) (some_ : 0 < p.size) :
    Mapping.mapRange (i.headers.map (·.1)) size p.addr p.size = some p.offset := by
  have good := readable h whole small words
  obtain ⟨-,-,-,mapped,-,-,-,-,-,-,-,-,-,-,paged,-,-⟩ := Good.part h
  have order := paged_pairs paged
  unfold LayoutImage.mapped at mapped
  have there := List.all_eq_true.mp mapped _ mem
  simp only [filled,Bool.false_or,List.any_eq_true] at there
  obtain ⟨x,load,stored_⟩ := there
  unfold LayoutImage.stored at stored_
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at stored_
  obtain ⟨⟨low,high⟩,place⟩ := stored_
  obtain ⟨head,kind⟩ := mem_loads.mp (show (x.1,x.2.1,x.2.2) ∈ i.loads from load)
  have fine : Mapping.well size x.1 = true := by
    have := List.all_eq_true.mp good x.1 (List.mem_map.mpr ⟨x,head,rfl⟩)
    simp only [kind,bne_self_eq_false,Bool.false_or,Bool.and_eq_true] at this
    exact this.1
  have wells := of_decide_eq_true fine
  have hits : Mapping.hit p.addr x.1 = true := by
    unfold Mapping.hit; exact decide_eq_true ⟨kind,low,by omega⟩
  have found : ((i.headers.map (·.1)).find? (Mapping.hit p.addr)).isSome := by
    rw [List.find?_isSome]; exact ⟨x.1,List.mem_map.mpr ⟨x,head,rfl⟩,hits⟩
  obtain ⟨y,is⟩ := Option.isSome_iff_exists.mp found
  have same : y = x.1 := by
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some is)
    have hit_ := List.find?_some is
    unfold Mapping.hit at hit_
    obtain ⟨kz,lz,hz⟩ := of_decide_eq_true hit_
    have lload : z ∈ i.loads := mem_loads.mpr ⟨mz,kz⟩
    by_cases e : z = x
    · rw [e]
    have wz : Mapping.well size z.1 = true := by
      have := List.all_eq_true.mp good z.1 (List.mem_map.mpr ⟨z,mz,rfl⟩)
      simp only [kz,bne_self_eq_false,Bool.false_or,Bool.and_eq_true] at this
      exact this.1
    have wz := of_decide_eq_true wz
    have := pair_of (R := fun s t : Header => s.1.vaddr+s.1.memsz ≤ t.1.vaddr ∨ t.1.vaddr+t.1.memsz ≤ s.1.vaddr) (fun _ _ => Or.symm) (order.imp .inl) lload load e
    omega
  unfold Mapping.mapRange
  rw [is,same]
  simp only [bind,Option.bind,Mapping.translate,place]
  exact ite_eq_left ⟨fine,high⟩

/-- **A table of relocations in a room of its own** is in the file, if its size is that of whole rows. -/
theorem room_fits {b : ByteArray} {ts : Relr.Elf.Tags} {address size row : Nat} (h : ∀ c ∈ i.parts q rooms lead, c.2 = true) (whole : i.finish ≤ b.size) (small : b.size ≤ Mapping.limit)
    (words : ∀ x ∈ i.headers, x.1.offset < 2^64) (shown : View.segments_ b = i.headers.map (·.1))
    (seated : ∀ a n, ts.lookup address = some a → ts.lookup size = some n → n % row = 0 ∧ ∃ r p, (r,p) ∈ i.solid rooms ∧ r.zero = false ∧ p.addr = a ∧ p.size = n) :
    View.Fits b ts address size row := by
  intro a n is_a is_n
  obtain ⟨rows,r,p,mem,filled,rfl,rfl⟩ := seated a n is_a is_n
  refine ⟨rows,?_⟩
  have some_ : 0 < p.size := by
    have := (List.mem_filter.mp mem).2
    simp only [Bool.and_eq_true,bne_iff_ne] at this
    omega
  rw [shown,room_mapped h whole small words mem filled some_]; rfl

#print axioms room_mapped
#print axioms room_fits
end SystemLink.Stages
