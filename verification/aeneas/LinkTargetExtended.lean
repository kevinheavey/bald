import LinkTargetRow

/-! Project SHT_SYMTAB_SHNDX into the slice read by the native
symbol lookup. Its entries follow the original ELF symbol numbers,
including local symbols and the null entry. -/
open Aeneas Aeneas.Std Relr.Extracted.Reader Relr.Elf Relr.Elf.Objects LinkObjects
namespace LinkReference.Binding
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

def extra (b : ByteArray) (f : FileInfo) : Slice Std.U32 :=
  match f.sections[f.table]? with
  | none => ⟨0,.nil,Nat.zero_le _⟩
  | some st =>
    match indexTable b f.sections st with
    | .ok (some t) =>
      .from ((List.range (min Std.Usize.max f.symbols.size)).map fun i =>
        scalar (number b (t.start + 4*i) 4)) (by simp)
    | _ => ⟨0,.nil,Nat.zero_le _⟩

inductive SectionField (xs : Slice Std.U32) (i : Nat) : Nat → Nat → Prop
  | short (s : Nat) (fit : s < 0xff00) : SectionField xs i s s
  | absolute : SectionField xs i 0xfff1 inputAbs
  | common : SectionField xs i 0xfff2 inputCommon
  | largeCommon : SectionField xs i 0xff02 inputLargeCommon
  | extended (s : Nat) (high : 0xff00 ≤ s) (fit : s < 2^32)
      (word : xs.val[i]? = some (scalar s)) : SectionField xs i 0xffff s

variable {b : ByteArray} {f : FileInfo} {i raw sec : Nat} {xs : Slice Std.U32}

theorem SectionField.width (h : SectionField xs i raw sec) : raw < 2^16 := by
  cases h <;> omega

theorem SectionField.escape (h : SectionField xs i raw sec) (tag : raw = 0xffff) :
    xs.val[i]? = some (scalar sec) := by
  cases h <;> first | assumption | omega

theorem projected (read : readInfoAs 8 1 b = .ok f)
    (inside : i < min Std.Usize.max f.symbols.size)
    (decoded : sectionIndex b f i raw = .ok sec) : SectionField (extra b f) i raw sec := by
  have input : number b 16 2 = 1 := by
    obtain ⟨_,header,_⟩ := bind_read read
    have hdr := checked header
    simp only [Bool.and_eq_true,beq_iff_eq] at hdr
    exact hdr.1.1.1.1.2
  simp only [sectionIndex,indexedFile,input,beq_self_eq_true,Bool.true_or,ite_true] at decoded
  cases slot : f.sections[f.table]? with
  | none => simp [slot,throw] at decoded
  | some st =>
    simp only [slot] at decoded
    obtain ⟨ext,table,index⟩ := bind_read decoded
    unfold resolveIndex at index
    dsimp only at index
    split at index
    · rename_i escaped
      obtain ⟨_,bounds,result⟩ := bind_read index
      have valid := checked bounds
      cases ext with
      | none => simp at valid
      | some t =>
        have limit := (tables read).1 ▸ (tables read).2.1
        simp at valid
        have eq := Except.ok.inj result
        rw [eq_of_beq escaped,← eq]
        exact .extended _ valid.1 (Nat.lt_trans (of_decide_eq_true valid.2) limit)
          (by simp [extra,slot,table,inside])
    obtain ⟨_,_,index⟩ := bind_read index
    split at index
    · rename_i short
      obtain ⟨_,_,result⟩ := bind_read index
      rw [← Except.ok.inj result]
      exact .short _ short
    obtain ⟨_,tag,result⟩ := bind_read index
    have valid := checked tag
    simp at valid
    rw [← Except.ok.inj result]
    rcases valid with (rfl | rfl) | ⟨rfl,_⟩
    · exact .absolute
    · exact .common
    · exact .largeCommon

theorem SectionField.bound (h : SectionField xs i raw sec) : sec < LinkIndex.stride := by
  cases h <;> unfold LinkIndex.stride <;> first | decide | omega

theorem SectionField.cast {n : Std.U32} (h : SectionField xs i n.val sec) :
    SectionField xs i (UScalar.cast .U16 n).val sec := by
  have width := h.width
  have eq : (UScalar.cast .U16 n).val = n.val := by simp; omega
  rw [eq]; exact h

/-- A nonzero physical section can have a reserved number.
Only the raw tag decides whether to consult the auxiliary slice. -/
theorem SectionField.physical (h : SectionField xs i raw sec) (pos : 0 < sec) (lim : sec < 2^32) :
    raw ≠ 0 ∧ raw ≠ 0xfff1 ∧
      ((raw = sec ∧ raw < 0xff00) ∨ (raw = 0xffff ∧ xs.val[i]? = some (scalar sec))) := by
  cases h with
  | short _ fit => exact ⟨by omega,by omega,.inl ⟨rfl,fit⟩⟩
  | absolute => unfold inputAbs at lim; omega
  | common => unfold inputCommon at lim; omega
  | largeCommon => unfold inputLargeCommon at lim; omega
  | extended _ _ _ word => exact ⟨by decide,by decide,.inr ⟨rfl,word⟩⟩

theorem SectionField.transfer {ys : Slice Std.U32} (h : SectionField xs i raw sec)
    (read : raw = 0xffff → ys.val[i]? = some (scalar sec)) : SectionField ys i raw sec := by
  cases h with
  | short _ fit => exact .short _ fit
  | absolute => exact .absolute
  | common => exact .common
  | largeCommon => exact .largeCommon
  | extended _ high fit => exact .extended _ high fit (read rfl)

theorem read_projected {row : Objects.Symbol} (size : b.size ≤ Std.Usize.max)
    (read : readInfoAs 8 1 b = .ok f) (slot : f.symbols[i]? = some row) :
    ∃ s key, Reads b f i s key ∧ SameSymbol s key row ∧
      SectionField (extra b f) i s.shndx.val row.sect ∧ i < min Std.Usize.max f.symbols.size := by
  obtain ⟨s,key,decoded,same,idx⟩ := read_indexed_row size (tables read) slot
  have valid : i < min Std.Usize.max f.symbols.size := by
    have := (Array.getElem?_eq_some_iff.mp slot).choose
    have := (tables read).symbol_bytes
    omega
  exact ⟨s,key,decoded,same,projected read valid idx,valid⟩

end LinkReference.Binding
