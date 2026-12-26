import ShortLazyProofs

/-! Agreement about individual objects suffices for all the archive-index
and demand-order facts used by the lazy search. -/
namespace Short.Ahead
open CoreLink (letters Demand Offer)
open SystemLink (ObjectFile Claim)
open SystemLink.Lazy

private def refs (ss : List Symbol) :=
  (ss.filter fun s => s.bind != 0 && s.bind != 2 && s.place == 0).map (·.name)

private def queue (ds : Array Demand) :=
  ((ds.toList.filter (·.pulls)).map (·.name)).map letters

private theorem rows {o : Object} {f : ObjectFile} (h : SameObject o f) :
    o.needs = queue (f.summary {}).demands ∧ (f.summary {}).demands.size ≤ o.symbols.size := by
  have order : o.needs = refs ((List.range' 1 (f.symbols.size-1)).map fun i => o.symbols[i]!) := by
    have all : o.symbols.toList = (List.range o.symbols.size).map fun i => o.symbols[i]! := by
      apply List.ext_getElem
      · simp
      intro i hi _
      simp only [Array.length_toList] at hi
      simp [getElem!_pos o.symbols i hi]
    change refs o.symbols.toList = _
    rw [all,h.count,List.range_eq_range']
    cases e : o.symbols.size with
    | zero => rfl
    | succ k =>
      have lt : 0 < o.symbols.size := by omega
      have b := (h.first _ (Array.getElem?_eq_getElem lt)).1
      simp [List.range',refs,getElem!_pos o.symbols 0 lt,b]
  rw [order]
  suffices refs ((List.range' 1 (f.symbols.size-1)).map fun i => o.symbols[i]!) = queue (f.summary {}).demands ∧
      (f.summary {}).demands.size ≤ (List.range' 1 (f.symbols.size-1)).length by
    refine ⟨this.1,Nat.le_trans this.2 ?_⟩
    simp [h.count]
  unfold ObjectFile.summary
  simp only [Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,Id.run_bind,Id.run_pure,Nat.add_sub_cancel,Nat.div_one]
  apply CoreLink.loop_run (P := fun is (r : Array (Offer Claim) × Array Demand) =>
    refs (is.map fun i => o.symbols[i]!) = queue r.2 ∧ r.2.size ≤ is.length)
  · exact ⟨rfl,Nat.le_refl _⟩
  intro before i after r eq inv
  have hi : i ∈ List.range' 1 (f.symbols.size-1) := by rw [eq]; simp
  simp only [List.mem_range'_1] at hi
  have lt : i < o.symbols.size := by have := h.count; omega
  obtain ⟨spelt,bind,_,_,place⟩ := h.symbols i _ (Array.getElem?_eq_getElem lt) (by omega)
  have zero : f.symbols[i]!.location = .undefined ↔ o.symbols[i].place = 0 := by
    rcases place with ⟨l,p,_⟩ | ⟨l,p,_⟩ | ⟨l,p,_⟩ | ⟨l,p,_⟩ <;> simp [l,p]
  have name : SystemLink.referenceName f.symbols[i]!.name = f.symbols[i]!.name := by
    rw [SystemLink.referenceName,SystemLink.splitVersion,h.plain i (by omega)]
  have prev := inv.1
  unfold refs queue at prev
  have size := inv.2
  by_cases h0 : f.symbols[i]!.binding = 0
  · refine ⟨r,by simp [h0],?_,by simp; omega⟩
    simp [refs,getElem!_pos o.symbols i lt,← bind,h0,prev,queue]
  by_cases h1 : f.symbols[i]!.location = .undefined
  · refine ⟨(r.1,r.2.push ⟨SystemLink.referenceName f.symbols[i]!.name,i,f.symbols[i]!.binding != 2,f.symbols[i]!.binding != 2⟩),
      by simp [h0,h1],?_,by simp; omega⟩
    by_cases weak : f.symbols[i]!.binding = 2 <;>
      simp [refs,queue,getElem!_pos o.symbols i lt,← bind,h0,zero.mp h1,prev,name,spelt,weak]
  have nz := mt zero.mpr h1
  by_cases h2 : f.loses {} f.symbols[i]! = false
  · refine ⟨(r.1 ++ ((SystemLink.definedNames f.symbols[i]!.name).map fun n => Offer.mk n i f.symbols[i]!.claim).toArray,r.2),
      by simp [h0,h1,h2,SystemLink.InputSymbol.claim],?_,by simp; omega⟩
    simp [refs,queue,getElem!_pos o.symbols i lt,nz,prev]
  · refine ⟨r,by simp [h0,h1,h2],?_,by simp; omega⟩
    simp [refs,queue,getElem!_pos o.symbols i lt,nz,prev]

variable [Tag]

theorem file_of_fits {m : Candidate} {d : SystemLink.Candidate} (fit : Fits m d) (p : Plain m.1) : File m d := by
  obtain ⟨f,rfl,h⟩ := fit.shape
  obtain ⟨asks,bound⟩ := rows h.toSameObject
  refine ⟨fit,p,fun n => ?_,?_,asks,bound⟩
  · simp only [supplies,Array.any_eq_true',Bool.and_eq_true,beq_iff_eq,bne_iff_ne,SystemLink.Candidate.listed,
      List.mem_map,List.mem_filter,Array.mem_toList_iff,and_assoc]
    rw [h.offer_each (fun a => (SystemLink.definedNames f.symbols[a.symbol]!.name).head? = some a.name ∧ a.name = n)]
    constructor
    · rintro ⟨s,hs,e,b,pl⟩
      obtain ⟨i,hi⟩ := Array.getElem?_of_mem hs
      have ne : i ≠ 0 := by rintro rfl; exact b (h.first _ hi).1
      have lt : i < f.symbols.size := by rw [h.count]; exact (Array.getElem?_eq_some_iff.mp hi).1
      exact ⟨i,s,hi,ne,b,pl,by simp [SystemLink.definedNames,h.plain i lt],letters_eq.mp ((h.symbols i s hi ne).1.trans e)⟩
    · rintro ⟨i,s,hi,ne,b,pl,_,e⟩
      exact ⟨s,Array.mem_of_getElem? hi,(h.symbols i s hi ne).1.symm.trans (congrArg letters e),b,pl⟩
  · intro s hs b
    obtain ⟨i,hi⟩ := Array.getElem?_of_mem hs
    exact ⟨_,(h.symbols i s hi (by rintro rfl; exact b (h.first _ hi).1)).1.symm⟩

end Short.Ahead
