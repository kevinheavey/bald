import ShortDecodeProofs

/-! The file information common to the freestanding and whole-link object
readers. Acceptance is deliberately a hypothesis on each side. -/
namespace SystemLink.Reader
open Relr.Elf Relr.Elf.Objects
open CoreLink (bind_ok)
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
attribute [local irreducible] Relr.Elf.number Short.num Objects.sectionCount Format.sectionCount

private theorem count_eq (b : ByteArray) (positive : 0 < Format.sectionCount {} b) :
    Format.sectionCount {} b = sectionCount b := by
  rw [Short.sections_count positive]
  simp only [Short.readSections,Array.size_map,Array.size_range,sectionCount,Short.num_eq,beq_iff_eq]

/-- The old reader validates more than the index words. In particular its
companion cannot be an allocated contribution, even if a symbol names it. -/
private theorem companion {b : ByteArray} {ss : Array Section} {st : Section} {extra : Option Section}
    (ok : indexTable b ss st = .ok extra) :
    extra = (ss.filter (·.kind == 18))[0]? ∧
    ∀ t ∈ ss, t.kind = 18 → t.link = st.index ∧ t.flags = 0 ∧ t.size = st.size / 24 * 4 := by
  unfold indexTable at ok
  dsimp only at ok
  rw [← Array.toList_filter] at ok
  have mem : ∀ t ∈ ss, t.kind = 18 → t ∈ (ss.filter (·.kind == 18)).toList :=
    fun t h k => by simp [h,k]
  generalize ss.filter (·.kind == 18) = ts at ok mem ⊢
  obtain ⟨_|⟨t,_|ts⟩⟩ := ts
  · cases ok
    exact ⟨rfl,fun s h k => by cases mem s h k⟩
  · rw [ite_eq_right (by intro h; cases h)] at ok
    obtain ⟨_,check,eq⟩ := bind_ok.mp ok
    cases eq
    have check := Short.checked check
    simp only [Bool.and_eq_true,beq_iff_eq] at check
    refine ⟨rfl,fun s h k => ?_⟩
    have same : s = t := List.mem_singleton.mp (mem s h k)
    subst s
    exact ⟨check.1.1.1.1.1.1.1,check.1.1.1.1.1.2,check.1.1.1.2⟩
  · cases ok

/-- Successful reads agree on the entire directory, table number and every
field of every symbol. The second conclusion records which section, if any,
is the companion of this table. -/
theorem sharedInfo {b : ByteArray} {f g : FileInfo}
    (old : readInfoAs 8 1 b = .ok f) (sys : Format.readInfo {} 1 62 b = .ok g) :
    f = g ∧ ∀ t ∈ f.sections, t.kind = 18 → t.link = f.table ∧ t.flags = 0 ∧ t.size = f.symbols.size * 4 := by
  unfold Format.readInfo at sys
  dsimp only at sys
  obtain ⟨_,_,sys⟩ := bind_ok.mp sys
  obtain ⟨_,checked,sys⟩ := bind_ok.mp sys
  have bounds := Short.checked checked
  simp only [Bool.and_eq_true,decide_eq_true_eq] at bounds
  rw [count_eq b bounds.1.1.1,ite_eq_left (show ((1 : Nat) == 1) = true from rfl)] at sys
  obtain ⟨_,_,sys⟩ := bind_ok.mp sys
  rw [ite_eq_left (show ((1 : Nat) == 1) = true from rfl)] at sys
  obtain ⟨_,_,sys⟩ := bind_ok.mp sys
  unfold readInfoAs readInfoFor at old
  dsimp only at old
  obtain ⟨_,_,old⟩ := bind_ok.mp old
  obtain ⟨_,_,old⟩ := bind_ok.mp old
  simp only [show (8 == 4) = false from rfl,Bool.false_eq_true,show (1 == 1) = true from rfl,↓reduceIte,
    List.toArray_range] at old
  obtain ⟨_,_,old⟩ := bind_ok.mp old
  simp only [show (8 == 8) = true from rfl,show (2 == 2) = true from rfl,Bool.true_and,Array.all_toList] at old
  -- Put both readers over the same array before distinguishing the symbol-free case.
  have same : (fun i => Format.readSection {} b i (Format.sections {} b + i * Format.section_ {})) =
      (fun i => Objects.readSection b 8 i (number b (24+2*8) 8 + i*64)) := rfl
  rw [same] at sys
  generalize (Array.range (sectionCount b)).map (fun i => Objects.readSection b 8 i (number b (24+2*8) 8 + i*64)) = ss at old sys
  by_cases free : ss.all symbolIndependent = true
  · rw [ite_eq_left free] at sys old
    obtain ⟨_,_,sys⟩ := bind_ok.mp sys
    obtain ⟨_,_,old⟩ := bind_ok.mp old
    cases old
    cases sys
    refine ⟨rfl,fun t ht k => ?_⟩
    have := Array.all_eq_true'.mp free t ht
    simp [symbolIndependent,k] at this
  rw [ite_eq_right free] at sys old
  split at old <;> try contradiction
  rename_i st onlyTable
  have one : ss.filter (·.kind == 2) = #[st] := by
    apply Array.ext'
    rw [Array.toList_filter]
    exact onlyTable
  rw [one,Short.singled] at sys
  split at old <;> try contradiction
  rename_i strings linked
  rw [linked] at sys
  obtain ⟨_,_,old⟩ := bind_ok.mp old
  obtain ⟨xs,parsed,old⟩ := bind_ok.mp old
  cases old
  rw [ite_eq_left (by rfl)] at parsed
  obtain ⟨extra,index,rows⟩ := bind_ok.mp parsed
  obtain ⟨eq,shape⟩ := companion index
  subst extra
  obtain ⟨_,_,sys⟩ := bind_ok.mp sys
  obtain ⟨_,_,sys⟩ := bind_ok.mp sys
  obtain ⟨_,_,sys⟩ := bind_ok.mp sys
  obtain ⟨ys,parsed,sys⟩ := bind_ok.mp sys
  cases sys
  obtain ⟨len,each⟩ := Short.mapM_ok rows
  rw [List.length_range] at len
  obtain ⟨size,atRow⟩ := Short.array_mapM_ok parsed
  rw [Array.size_range,show Format.symbol {} = 24 from rfl] at size
  refine ⟨?_,by simpa only [List.size_toArray,len] using shape⟩
  suffices xs.toArray = ys by rw [this]
  apply Array.ext
  · simp [len,size]
  intro i left right
  have lt : i < st.size / 24 := by omega
  obtain ⟨x,hx,ox⟩ := each i i (List.getElem?_range lt)
  obtain ⟨y,hy,sy⟩ := atRow i i (by simp [Format.symbol,lt])
  suffices x = y by
    rw [List.getElem_toArray,← Option.some.inj (hx.symm.trans (List.getElem?_eq_getElem (by simpa using left))),
      ← Option.some.inj (hy.symm.trans (Array.getElem?_eq_getElem right)),this]
  -- The old reader gets the name first and resolves st_shndx last. The
  -- system reader does these in reverse order, at the same symbol ordinal.
  obtain ⟨raw,rawRead,ox⟩ := bind_ok.mp ox
  obtain ⟨sect,resolve,ox⟩ := bind_ok.mp ox
  cases ox
  obtain ⟨name,named,rawRead⟩ := bind_ok.mp rawRead
  cases rawRead
  rw [Short.readSymbol_parts,show Format.symbol {} = 24 from rfl] at sy
  dsimp only at sy
  rw [ite_eq_right (show ¬(!(1 : Nat) == 1) = true by decide),ite_eq_left (show ((1 : Nat) == 1) = true from rfl)] at sy
  simp only [← Short.num_eq,Nat.mul_comm 24 i] at sy
  change resolveIndex b _ i (number b (st.start+i*24+6) 2) = .ok sect at resolve
  unfold resolveIndex at resolve
  dsimp only at resolve
  split at sy
  · rename_i escape
    rw [ite_eq_left escape] at resolve
    obtain ⟨_,_,resolve⟩ := bind_ok.mp resolve
    cases resolve
    obtain ⟨_,_,sy⟩ := bind_ok.mp sy
    obtain ⟨_,eq,sy⟩ := bind_ok.mp sy
    cases eq
    obtain ⟨_,n,sy⟩ := bind_ok.mp sy
    cases sy
    cases Except.ok.inj (named.symm.trans n)
    rfl
  · rename_i direct
    rw [ite_eq_right direct] at resolve
    obtain ⟨_,_,resolve⟩ := bind_ok.mp resolve
    obtain ⟨_,_,sy⟩ := bind_ok.mp sy
    split at sy <;> split at resolve <;> try contradiction
    all_goals
      obtain ⟨_,_,resolve⟩ := bind_ok.mp resolve
      cases resolve
      obtain ⟨_,_,sy⟩ := bind_ok.mp sy
      obtain ⟨_,eq,sy⟩ := bind_ok.mp sy
      cases eq
      obtain ⟨_,n,sy⟩ := bind_ok.mp sy
      cases sy
      cases Except.ok.inj (named.symm.trans n)
      rfl

variable {b : ByteArray} {path : String} {o : ObjectFile} {f : FileInfo}

/-- Keep both descriptions of the actual object returned to the driver.
They now refer to the very table used in the older parser proofs. -/
structure Retained (path : String) (b : ByteArray) (o : ObjectFile) (f : FileInfo) : Prop where
  reads : Reads path b f o
  decoded : Short.Decoded b o f
  indices : ∀ t ∈ f.sections, t.kind = 18 → t.link = f.table ∧ t.flags = 0 ∧ t.size = f.symbols.size * 4

theorem retained (read : ObjectFile.read path b = .ok o) (x86 : o.machine = .x86)
    (old : readInfoAs 8 1 b = .ok f) : Retained path b o f := by
  obtain ⟨g,r⟩ := ObjectFile.read_reads read
  have info := r.info
  rw [x86] at info
  obtain ⟨rfl,indices⟩ := sharedInfo old info
  refine ⟨r,?_,indices⟩
  have ok := label_ok read
  cases h : ObjectFile.decode b with
  | error => rw [h] at ok; cases ok
  | ok raw =>
    rw [h] at ok
    cases Except.ok.inj ok
    obtain ⟨i,d⟩ := Short.decoded h x86
    cases (sharedInfo old d.info).1
    exact ⟨d.tables,d.info,d.sections,d.count,d.symbols,d.empty,d.comdats,d.groups⟩

/-- Instantiate bad with Malformed b. The fit premise then unfolds from
the negation of Unfit, including the case of a failed older read. -/
theorem retained_of_fit {bad : FileInfo → Prop} (read : ObjectFile.read path b = .ok o)
    (x86 : o.machine = .x86) (fit : ¬ ∀ i, readInfoAs 8 1 b = .ok i → bad i) :
    ∃ i, readInfoAs 8 1 b = .ok i ∧ ¬ bad i ∧ Retained path b o i := by
  cases h : readInfoAs 8 1 b with
  | error e => exact (fit (fun i ok => by rw [h] at ok; cases ok)).elim
  | ok i =>
    refine ⟨i,rfl,?_,retained read x86 h⟩
    intro wrong
    apply fit
    intro j ok
    cases Except.ok.inj (h.symm.trans ok)
    exact wrong

/-- Symbol references do not make the companion into loaded data. The
directory and its indices remain observable even when the bytes are not
loaded. Nothing here assumes that all unloaded sections have empty data. -/
theorem Retained.companion_unloaded (r : Retained path b o f) {k : Nat} {t : Section} {c : Contribution}
    (atK : f.sections[k]? = some t) (kind : t.kind = 18) (stored : o.sections[k]? = some c) :
    c.alloc = false ∧ c.relocs = #[] ∧ c.data = if c.name == ".rustc" then b.extract t.start (t.start+t.size) else .empty := by
  have flags := (r.indices t (Array.mem_of_getElem? atK) kind).2.1
  obtain ⟨s,hs,same⟩ := r.reads.sections.2 k c stored
  cases Option.some.inj (hs.symm.trans atK)
  simpa [studied,kind] using same.unflagged flags (by omega)

/-- A direct, nonzero section number is a location even if the section is
metadata. Use the section's flags separately for claims about payload. -/
theorem Retained.direct (r : Retained path b o f) {i : Nat} {z : Symbol}
    (row : f.symbols[i]? = some z) (nz : i ≠ 0) (defined : z.sect ≠ 0) (small : z.sect < 0xff00) :
    o.symbols[i]!.location = .inside z.sect := by
  rw [(r.decoded.symbols i z row nz).2.2.2.1]
  simp [Short.placed,defined,show z.sect ≠ 0x10000fff1 by omega,show z.sect ≠ 0x10000fff2 by omega,
    show z.sect ≠ 0x10000ff02 by omega]

#print axioms sharedInfo
#print axioms retained
#print axioms retained_of_fit
#print axioms Retained.companion_unloaded
#print axioms Retained.direct
end SystemLink.Reader
