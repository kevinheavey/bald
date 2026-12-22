import LinkReferenceTables

/-! An extended symbol names a physical section. Resolve its exact
32-bit index word in the linked table before qualifying it by file.
Reserved 16-bit values remain outside the physical range. -/
namespace LinkObjects
open Relr.Elf Relr.Elf.Objects
set_option maxRecDepth 4096

variable {b : ByteArray} {st t : Section} {i raw resolved : Nat}

/-- Even when section zero carries a count, a file with no symbol
table contributes no symbol rows. -/
theorem Tables.symbol_bytes {f : FileInfo} (t : Tables b f) :
    f.symbols.size * 24 ≤ b.size := by
  obtain ⟨_,_,_,st,_,_,_,_,limit,_,_,_,count,_⟩ := t
  split at count <;> omega

private theorem linked {sections} (read : indexTable b sections st = .ok (some t)) :
    sections.toList.filter (·.kind == 18) = [t] ∧ t.link = st.index ∧
    t.size = st.size / 24 * 4 ∧ t.start + t.size ≤ b.size := by
  unfold indexTable at read
  dsimp only at read
  split at read
  · simp [pure,Except.pure] at read
  split at read <;> try contradiction
  rename_i row matchTable
  obtain ⟨_,flags,result⟩ := bind_read read
  simp only [pure,Except.pure,Except.ok.injEq,Option.some.injEq] at result
  subst row
  have ok := checked flags
  simp at ok
  exact ⟨matchTable,ok.1.1.1.1.1.1.1,ok.1.1.1.2,ok.1.2⟩

theorem SymbolIndex.extended (input : number b 16 2 = 1)
    (ok : SymbolIndex b st i 0xffff resolved) (inside : i < st.size/24) :
    0xff00 ≤ resolved ∧ resolved < sectionCount b ∧
    ∃ t : Section, t.kind = 18 ∧ t.link = st.index ∧ t.size = st.size / 24 * 4 ∧
      t.start + 4*i + 4 ≤ t.start + t.size ∧ t.start + t.size ≤ b.size ∧
      resolved = number b (t.start + 4*i) 4 := by
  simp only [SymbolIndex,indexedFile,input,beq_self_eq_true,Bool.true_or,ite_true] at ok
  obtain ⟨extra,read,word⟩ := ok
  unfold resolveIndex at word
  simp only [beq_self_eq_true,ite_true] at word
  obtain ⟨_,bounds,res⟩ := bind_read word
  have valid := checked bounds
  cases extra with
  | none => simp at valid
  | some t =>
    obtain ⟨rows,link,len,hi⟩ := linked read
    have kind := (List.mem_filter.mp (show t ∈ _ by rw [rows]; exact .head _)).2
    simp at valid
    simp only [pure,Except.pure,Except.ok.injEq,Option.elim_some] at res
    subst resolved
    exact ⟨valid.1,of_decide_eq_true valid.2,t,eq_of_beq kind,link,len,by omega,hi,rfl⟩

/-- A physical section can only come from an in-range direct
index or a checked word at the same ordinal in the linked table. -/
def Encoding (b : ByteArray) (raw resolved : Nat) : Prop :=
  (raw < 0xff00 ∧ resolved = raw ∧ raw < sectionCount b) ∨
  (raw = 0xffff ∧ 0xff00 ≤ resolved ∧ resolved < sectionCount b) ∨
  (raw = 0xfff1 ∧ resolved = inputAbs) ∨
  (raw = 0xfff2 ∧ resolved = inputCommon) ∨
  (raw = 0xff02 ∧ number b 18 2 = 62 ∧ resolved = inputLargeCommon)

private theorem classifyIndex {extra} (word : resolveIndex b extra i raw = .ok resolved) :
    Encoding b raw resolved := by
  unfold resolveIndex at word
  dsimp only at word
  split at word
  · rename_i escaped
    obtain ⟨_,bounds,read⟩ := bind_read word
    have valid := checked bounds
    simp only [ge_iff_le,Bool.and_eq_true,decide_eq_true_eq] at valid
    have eq := Except.ok.inj read
    exact .inr (.inl ⟨eq_of_beq escaped,eq ▸ valid.1,eq ▸ valid.2⟩)
  obtain ⟨_,_,word⟩ := bind_read word
  split at word
  · rename_i small
    obtain ⟨_,bound,read⟩ := bind_read word
    exact .inl ⟨small,(Except.ok.inj read).symm,of_decide_eq_true (checked bound)⟩
  obtain ⟨_,tag,read⟩ := bind_read word
  have valid := checked tag
  simp at valid
  have := Except.ok.inj read
  unfold Encoding inputAbs inputCommon inputLargeCommon
  omega

theorem SymbolIndex.encoding (input : number b 16 2 = 1)
    (ok : SymbolIndex b st i raw resolved) : Encoding b raw resolved := by
  simp only [SymbolIndex,indexedFile,input,beq_self_eq_true,Bool.true_or,ite_true] at ok
  obtain ⟨_,_,word⟩ := ok
  exact classifyIndex word

/-- A high physical section must use the escape even when its low
half spells a reserved index. -/
theorem SymbolIndex.escape_iff (input : number b 16 2 = 1)
    (count : sectionCount b < 2^32) (ok : SymbolIndex b st i raw resolved) :
    raw = 0xffff ↔ 0xff00 ≤ resolved ∧ resolved < sectionCount b := by
  have enc := ok.encoding input
  unfold Encoding inputAbs inputCommon inputLargeCommon at enc
  omega

theorem SymbolIndex.reserved (input : number b 16 2 = 1)
    (ok : SymbolIndex b st i raw resolved) (reserved : raw = 0xfff1 ∨ raw = 0xfff2) :
    resolved = 0x100000000 + raw := by
  have enc := ok.encoding input
  unfold Encoding inputAbs inputCommon inputLargeCommon at enc
  omega

/-- Relation between the field returned by a raw ELF64 symbol reader
and the section number used by the linker after reading the index table. -/
def IndexField (resolved raw : Nat) : Prop :=
  (resolved = raw ∧ raw < 2^32) ∨
  (raw = 0xffff ∧ 0xff00 ≤ resolved ∧ resolved < 2^32) ∨
  ((raw = 0xfff1 ∨ raw = 0xfff2 ∨ raw = 0xff02) ∧ resolved = 2^32 + raw)

theorem SymbolIndex.field (ok : SymbolIndex b st i raw resolved)
    (width : raw < 2^32) (count : sectionCount b < 2^32) : IndexField resolved raw := by
  unfold SymbolIndex at ok
  split at ok
  · obtain ⟨extra,_,word⟩ := ok
    have enc := classifyIndex word
    unfold Encoding inputAbs inputCommon inputLargeCommon at enc
    unfold IndexField
    omega
  · exact .inl ⟨ok,width⟩

theorem IndexField.direct (ok : IndexField resolved raw) (lt : resolved < 0xff00) : raw = resolved := by
  unfold IndexField at ok
  omega

theorem IndexField.absolute (ok : IndexField resolved raw) (tag : resolved = inputAbs) : raw = shnAbs := by
  unfold IndexField at ok
  unfold inputAbs at tag
  unfold shnAbs
  omega

theorem IndexField.common (ok : IndexField resolved raw) (tag : resolved = inputCommon) : raw = 0xfff2 := by
  unfold IndexField at ok
  unfold inputCommon at tag
  omega

theorem IndexField.zero (ok : IndexField resolved raw) : raw = 0 ↔ resolved = 0 := by
  unfold IndexField at ok
  omega

end LinkObjects
