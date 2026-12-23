import PeLinkSystemProofs

/-! What a link means for exceptions. Windows finds a function by its row in the
exception directory, follows the row to an unwind record, and calls the
routine that the record names. Each of these steps is a relocated field of
the inputs, so each leads to the definition that symbol resolution chose. -/
namespace PeLink.Link
open CoreLink CoreLink.Patch Relr

variable {x : Plan} {b : ByteArray} {v : View} {r : Runtime}

/-- `n` is the address of a target plus an addend, relative to the image. -/
def Reaches (n : Nat) (t : Reloc.Target) (addend : Int) : Prop := 0 ≤ t.rva+addend → (n : Int) = t.rva+addend

/-- The rule of IMAGE_REL_AMD64_ADDR32NB and IMAGE_REL_I386_DIR32NB. -/
def imageRelative : Reloc.Rule := ⟨.rva,.bytes 4 .either⟩

/-- The addend of a relocation of four bytes. -/
def addend (p : Part) (q : Fixup) : Int := Reloc.extend 32 (Elf.number p.section_.data q.offset 4)+q.addend

/-- What the inputs say about one row of a part: its three fields, wherever a
relocation computes them. -/
def Asked (x : Plan) (p : Part) (i : Nat) (u : Unwind) : Prop :=
  ∀ q ∈ p.section_.fixups.toList, Reloc.entry x.dialect x.job.target q.kind = .rule imageRelative →
    ∀ t, x.target p q = .ok (some t) →
      (q.offset = 12*i → Reaches u.start t (addend p q)) ∧ (q.offset = 12*i+4 → Reaches u.stop t (addend p q)) ∧
        (q.offset = 12*i+8 → Reaches u.data t (addend p q))

/-- A relocated field of a part's new contents reaches its target. -/
private theorem reaches {p : Part} {d : ByteArray} (ok : Relocated x p d) {q : Fixup} (hq : q ∈ p.section_.fixups.toList)
    (hk : Reloc.entry x.dialect x.job.target q.kind = .rule imageRelative) {t : Reloc.Target} (ht : x.target p q = .ok (some t)) :
    Reaches (Elf.number d q.offset 4) t (addend p q) := by
  obtain ⟨_,fs,e,_,values,_⟩ := ok
  obtain ⟨f,hf,offset,width,_,apply⟩ := relocated e hq hk ht
  have value := (values f hf).2
  have w : imageRelative.field.width = 4 := rfl
  rw [offset,width,w] at value
  rw [value]
  have := (Reloc.rva_reaches apply).1
  simp only [w] at this
  intro pos
  unfold addend at pos ⊢
  have := this pos
  omega

private theorem field_ok {b : ByteArray} {p n : Nat} (h : p+n ≤ b.size) : CoreLink.field b p n = .ok (Elf.number b p n) := by
  unfold CoreLink.field
  rw [ite_eq_left h]

/-- Every row of the inputs that is in the image is in the exception
directory, with the addresses that its relocations ask for. -/
theorem row_exact (h : Facts x b v r) {p : Part} (hp : p ∈ x.parts.toList) (rows : x.isUnwind p = true) {i : Nat}
    (inside : 12*i+12 ≤ p.section_.data.size) : ∃ u ∈ r.functions, Asked x p i u := by
  obtain ⟨d,hd,ok⟩ := h.tables p hp (by simp [Plan.isTable,rows])
  have size := ok.size
  obtain ⟨all,ha,e⟩ := bind_ok.mp h.rows
  obtain ⟨us,hu,part⟩ := (mapM_mem ha).2 p (List.mem_filter.mpr ⟨hp,rows⟩)
  obtain ⟨d',hd',part⟩ := bind_ok.mp part
  cases hd.symm.trans hd'
  obtain ⟨_,_,part⟩ := bind_ok.mp part
  obtain ⟨u,mem,row⟩ := (mapM_mem part).2 i (List.mem_range.mpr (by omega))
  simp only [field_ok (b := d) (p := 12*i) (n := 4) (by omega),field_ok (b := d) (p := 12*i+4) (n := 4) (by omega),
    field_ok (b := d) (p := 12*i+8) (n := 4) (by omega),bind,Except.bind,pure,Except.pure,Except.ok.injEq] at row
  subst row
  refine ⟨⟨Elf.number d (12*i) 4,Elf.number d (12*i+4) 4,Elf.number d (12*i+8) 4,false⟩,?_,fun q hq hk t ht => ?_⟩
  · rw [← h.unwind]
    simp only [pure,Except.pure,Except.ok.injEq] at e
    rw [← Array.mem_toList_iff,← e,List.mem_mergeSort,List.mem_flatten]
    exact ⟨us,hu,mem⟩
  · have := reaches ok hq hk ht
    exact ⟨fun e => e ▸ this,fun e => e ▸ this,fun e => e ▸ this⟩

/-- A function in the image that has a row in its object file can be unwound:
for every address in it Windows finds a row with what the inputs ask for,
and a sound record. `n` is the section with the row and `m` the one with the function. -/
theorem guarded_exact (h : Facts x b v r) {f : Nat} {o : ObjectFile} (hf : x.resolved.files[f]? = some (.object o))
    {n : Nat} {s : Section} (hs : o.sections[n]? = some s) (rows : isRows x.job s.name = true)
    {i : Nat} (inside : 12*i+12 ≤ s.data.size) {q : Fixup} (hq : q ∈ s.fixups.toList) (first : q.offset = 12*i)
    {t : Symbol} (ht : o.symbols[q.target]? = some t) {m : Nat} (place : t.location = .inside m)
    {to : Part} (hto : to ∈ x.parts.toList) (function : to.piece = (f,m)) :
    ∃ p ∈ x.parts.toList, p.piece = (f,n) ∧ p.section_ = s ∧ ∃ u ∈ r.functions, Asked x p i u ∧
      ∀ pc, u.start ≤ pc → pc < u.stop → lookup r.functions pc = some u ∧
        ∃ frame, (v.memory b).frame u = .ok frame ∧ Described (v.memory b) r.functions u frame := by
  have kept := h.guarded f o hf n s hs rows q hq (by omega) t ht
  simp only [place] at kept
  obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp (kept (by rw [← function,(h.own to hto).2]; rfl))
  obtain ⟨p,hp,piece,_⟩ := h.indexed _ _ ha
  have same : p.section_ = s := by
    have own := (h.own p hp).1
    simp only [sectionOf,piece,hf,hs,Option.some.injEq] at own
    exact own.symm
  obtain ⟨u,hu,asked⟩ := row_exact h hp (by rw [← same] at rows; exact rows) (i := i) (by rw [same]; exact inside)
  exact ⟨p,hp,piece,same,u,hu,asked,fun pc low high =>
    ⟨(lookup_exact h.runtime.frames.order).mpr ⟨hu,low,high⟩,h.runtime.frames.described u hu⟩⟩

/-- The routine that a record names is in the four bytes before its data. -/
private theorem tail_exact {m : Memory} {a : Nat} {c : X64.Record} (h : X64.record m a = .ok c) {uses address data : Nat}
    (tail : c.tail = .handler uses address data) : 4 ≤ data ∧ m.number (data-4) 4 = .ok address := by
  unfold X64.record at h
  obtain ⟨head,_,h⟩ := bind_ok.mp h
  obtain ⟨count,_,h⟩ := bind_ok.mp h
  obtain ⟨_,_,h⟩ := bind_ok.mp h
  obtain ⟨_,_,h⟩ := bind_ok.mp h
  obtain ⟨_,_,h⟩ := bind_ok.mp h
  simp only at h
  split at h
  case h_2 | h_3 | h_4 =>
    obtain ⟨y,hy,h⟩ := bind_ok.mp h
    obtain ⟨_,ht,h⟩ := bind_ok.mp h
    obtain ⟨_,_,h⟩ := bind_ok.mp h
    obtain ⟨_,_,h⟩ := bind_ok.mp h
    cases h
    cases ht
    cases tail
    exact ⟨Nat.le_add_left ..,by simpa using hy⟩
  case h_1 =>
    obtain ⟨_,ht,h⟩ := bind_ok.mp h
    obtain ⟨_,_,h⟩ := bind_ok.mp h
    obtain ⟨_,_,h⟩ := bind_ok.mp h
    cases h
    cases ht
    cases tail
  case h_5 =>
    obtain ⟨_,_,h⟩ := bind_ok.mp h
    obtain ⟨_,ht,h⟩ := bind_ok.mp h
    obtain ⟨_,_,h⟩ := bind_ok.mp h
    obtain ⟨_,_,h⟩ := bind_ok.mp h
    cases h
    cases ht
    cases tail
  case h_6 => obtain ⟨_,ht,_⟩ := bind_ok.mp h; cases ht

/-- Windows calls the routine that the input's unwind record names, such as
`__C_specific_handler`, and gives it the data that follows in the same section. -/
theorem handler_exact (h : Facts x b v r) {a : Nat} {c : X64.Record} (hc : X64.record (v.memory b) a = .ok c)
    {uses address data : Nat} (tail : c.tail = .handler uses address data) {p : Part} (hp : p ∈ x.parts.toList)
    (own : x.isTable p = false) {q : Fixup} (hq : q ∈ p.section_.fixups.toList) (here : p.address+q.offset+4 = data)
    (hk : Reloc.entry x.dialect x.job.target q.kind = .rule imageRelative) {t : Reloc.Target} (ht : x.target p q = .ok (some t)) :
    Reaches address t (addend p q) := by
  have full : p.section_.size ≠ 0 := by
    intro z
    have none : p.section_.fixups.toList = [] := by simpa using (h.sized p hp).2 z
    rw [none] at hq
    cases hq
  obtain ⟨s,ok⟩ := h.held p hp full own
  obtain ⟨_,fs,e,_⟩ := ok.contents
  obtain ⟨f,hf,offset,width,_,apply⟩ := relocated e hq hk ht
  have value := field_exact h hp own e hf
  have w : imageRelative.field.width = 4 := rfl
  rw [offset,width,w] at value
  have fits : q.offset+4 ≤ p.section_.size := by
    obtain ⟨_,gs,e',_,values,_⟩ := ok.contents
    cases e.symm.trans e'
    have := (values f hf).1
    have := ok.contents.size
    have := (h.sized p hp).1
    omega
  have mapped := number_agrees h.sound (covers_part (c := p.address+q.offset) (k := 4)
    (Option.isSome_iff_exists.mpr ⟨s,ok.region⟩) (by omega) (by omega))
  have found := (tail_exact hc tail).2
  rw [← here,Nat.add_sub_cancel,Memory.number_ok,mapped,value] at found
  have reach := (Reloc.rva_reaches apply).1
  simp only [w] at reach
  cases found
  intro pos
  unfold addend at pos ⊢
  have := reach pos
  omega

end PeLink.Link
