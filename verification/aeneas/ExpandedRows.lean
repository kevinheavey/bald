import BaldStage
import ExpandKeeps
import LinkCrelProofs
import LinkPreparedRows

/-! The relocations that stage 79 reads for a loaded section are the rows of the file's own tables, in any of their three forms. -/
namespace BaldStage
open LinkObjects LinkReference Relr.Elf Relr.Elf.Objects LinkReference.StaticRelocations
variable {σ : Type} [bald_output_apply_types.Foreign σ]

/-- The record as the reference decodes it. -/
def record (r : bald_output_apply_types.bald_elf_abi.Rela) : LinkCrel.Record :=
  ⟨r.r_offset.val,r.r_info.val / 2^32,r.r_info.val % 2^32,r.r_addend.bv.toNat⟩

private theorem value_append (xs ys : List Nat) : Relr.value (xs ++ ys) = Relr.value xs + 256^xs.length * Relr.value ys := by
  induction xs with
  | nil => simp [Relr.value]
  | cons x xs ih => simp only [List.cons_append,Relr.value,ih,List.length_cons,Nat.pow_succ]; ring

private theorem halves (b : ByteArray) (p : Nat) : number b p 8 / 2^32 = number b (p+4) 4 ∧ number b p 8 % 2^32 = number b p 4 := by
  have cut : Relr.Store.read (Relr.Elf.bytes b) p 8 = Relr.Store.read (Relr.Elf.bytes b) p 4 ++ Relr.Store.read (Relr.Elf.bytes b) (p+4) 4 := by
    have : List.range 8 = List.range 4 ++ (List.range 4).map (4 + ·) := by decide
    simp [Relr.Store.read,this,List.map_map,Function.comp_def,Nat.add_assoc]
  have low := (Metadata.number_octets b p 4).1
  unfold number at low ⊢
  rw [cut,value_append,Relr.Store.read_length]
  omega

theorem SameRow.record {c : ByteArray} {r : bald_output_apply_types.bald_elf_abi.Rela} {p : Nat} (h : SameRow c r p) : BaldStage.record r = StaticRelocations.row c p := by
  obtain ⟨a,b,d⟩ := h
  have two := halves c (p+8)
  simp only [BaldStage.record,StaticRelocations.row,a,b,d,two.1,two.2,Nat.add_assoc,Nat.reduceAdd]

/-- A table that the reference writes out keeps its rows, and it copies the others. -/
private theorem table_rows {b c : ByteArray} {f g : FileInfo} (read : readInfoAs 8 1 b = .ok f) (ok : StaticRelocations.expand b f = .ok (c,g))
    {k : Nat} {o u : Objects.Section} (here : f.sections[k]? = some o) (there : g.sections[k]? = some u) :
    u.relocations = o.relocations ∧ u.info = o.info ∧
      (o.relocations = true → ∀ rs, Edited.rowsIn b f o = some rs → (offsetsOf [u]).map (StaticRelocations.row c) = rs) := by
  cases e : encoded o with
  | false =>
    cases (expand_other read ok here e).symm.trans there
    refine ⟨rfl,rfl,fun rel rs rows => ?_⟩
    have kind : o.kind = 4 := by
      simp only [encoded,Bool.or_eq_false_iff,beq_eq_false_iff_ne] at e
      simp only [Objects.Section.relocations,Bool.or_eq_true,beq_iff_eq] at rel
      have := e.1; have := e.2
      omega
    unfold Edited.rowsIn at rows
    simp only [kind,beq_self_eq_true,ite_true] at rows
    split at rows
    · cases rows
      simp only [offsetsOf,List.flatMap_cons,List.flatMap_nil,kind,beq_self_eq_true,ite_true,List.append_nil,List.map_map]
      refine List.map_congr_left fun i mem => ?_
      have lt := List.mem_range.mp mem
      have same {q n : Nat} (low : o.start ≤ q) (high : q + n ≤ o.start + o.size) : number c q n = number b q n :=
        expand_bytes read ok here ⟨by omega,by omega⟩ low high
      simp only [Function.comp_apply,StaticRelocations.row,Nat.mul_comm 24 i]
      rw [same (by omega) (by omega),same (by omega) (by omega),same (by omega) (by omega),same (by omega) (by omega)]
    · cases rows
  | true =>
    obtain ⟨rs,u',made,at_,kind,_,info,_,_,size,_,all⟩ := expand_checked ok o (by rw [← Array.getElem?_toList] at here; exact List.mem_of_getElem? here) e
    rw [(LinkObjects.tables read).2.2.1 _ _ here |>.2.1,there] at at_
    cases at_
    have rel : o.relocations = true := by
      simp only [encoded,crelKind,Bool.or_eq_true,beq_iff_eq] at e
      simp only [Objects.Section.relocations,crelKind,Bool.or_eq_true,beq_iff_eq]
      omega
    refine ⟨by rw [rel]; simp [Objects.Section.relocations,kind],info,fun _ rs' rows => ?_⟩
    have not : o.kind ≠ 4 := by
      simp only [encoded,crelKind,Bool.or_eq_true,beq_iff_eq] at e
      omega
    unfold Edited.rowsIn at rows
    rw [ite_eq_right (by simpa using not),made] at rows
    cases rows
    simp only [offsetsOf,List.flatMap_cons,List.flatMap_nil,kind,beq_self_eq_true,ite_true,List.append_nil,List.map_map,size]
    rw [Nat.mul_div_cancel _ (by decide)]
    refine List.ext_getElem (by simp) fun i l1 l2 => ?_
    have := all rs[i] i (List.mem_zipIdx_iff_getElem?.mpr (by simp [List.getElem?_eq_getElem l2]))
    simpa [Nat.mul_comm] using this

/-- **The rows of a section are the same before and after the reference writes the tables out.** -/
theorem expanded_rows {b c : ByteArray} {f g : FileInfo} (read : readInfoAs 8 1 b = .ok f) (ok : StaticRelocations.expand b f = .ok (c,g))
    {s : Objects.Section} {rs} (rows : Edited.rowsFor b f s = some rs) : (rowOffsets g s).map (StaticRelocations.row c) = rs := by
  obtain ⟨_,_,size,_⟩ := expand_same read ok
  have all : List.Forall₂ (fun o u => u.relocations = o.relocations ∧ u.info = o.info ∧
      (o.relocations = true → ∀ rs, Edited.rowsIn b f o = some rs → (offsetsOf [u]).map (StaticRelocations.row c) = rs)) f.sections.toList g.sections.toList :=
    List.forall₂_iff_get.mpr ⟨by simp [size],fun k l1 l2 => table_rows read ok (k := k) (by simp at l1 ⊢) (by simp at l2 ⊢)⟩
  unfold Edited.rowsFor at rows
  unfold rowOffsets
  unfold tablesFor at rows ⊢
  revert rows rs
  generalize f.sections.toList = l at all
  generalize g.sections.toList = m at all
  induction all with
  | nil => intro rs rows; cases rows; rfl
  | @cons o u l m one _ ih =>
    intro rs rows
    obtain ⟨rel,info,same⟩ := one
    by_cases on : (o.info == s.index && o.relocations) = true
    · have on' : (u.info == s.index && u.relocations) = true := by rw [rel,info]; exact on
      simp only [List.filter_cons,on,on',ite_true] at rows ⊢
      simp only [List.mapM_cons,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at rows
      obtain ⟨_,⟨xs,first,ys,rest,rfl⟩,rfl⟩ := rows
      have more := ih (rs := ys.flatten) (by simp only [bind,Option.bind_eq_some_iff,pure,Option.some.injEq]; exact ⟨ys,rest,rfl⟩)
      simp only [Bool.and_eq_true] at on
      have now := same on.2 xs first
      unfold offsetsOf at more now ⊢
      rw [List.flatMap_cons,List.map_append,more]
      rw [List.flatMap_cons,List.flatMap_nil,List.append_nil] at now
      rw [now,List.flatten_cons]
    · have on' : ¬(u.info == s.index && u.relocations) = true := by rw [rel,info]; exact on
      simp only [List.filter_cons,on,on',ite_false,Bool.false_eq_true] at rows ⊢
      exact ih rows

/-- **What stage 79 reads for a loaded section are the rows of its tables.** The reference refuses a compressed one. -/
theorem Reads.rows_are {u : Parsed σ} {b : ByteArray} {f : FileInfo} (h : Reads u b f) {c : ByteArray} {g : FileInfo}
    (ok : StaticRelocations.expand b f = .ok (c,g)) {s : Objects.Section} (at_ : f.sections[s.index]? = some s) (loaded : s.flags &&& 2 ≠ 0)
    (plain : s.flags &&& 0x800 = 0) {rs} (rows : Edited.rowsFor b f s = some rs) : (u.rows s.index).map record = rs := by
  have there : g.sections[s.index]? = some s := by
    cases e : encoded s with
    | false => exact expand_other h.read ok at_ e
    | true =>
      obtain ⟨rs,_,made,_⟩ := expand_checked ok s (by rw [← Array.getElem?_toList] at at_; exact List.mem_of_getElem? at_) e
      unfold records at made
      split at made
      case h_2 => cases made
      obtain ⟨_,check,_⟩ := bind_read made
      have := LinkObjects.checked check
      simp only [Bool.and_eq_true,beq_iff_eq] at this
      exact absurd this.1.1.1.2 loaded
  have both := h.relocations c g ok s (by rw [← Array.getElem?_toList] at there; exact List.mem_of_getElem? there) loaded plain
  rw [← expanded_rows h.read ok rows]
  generalize u.rows s.index = l at both ⊢
  generalize rowOffsets g s = m at both ⊢
  induction both with
  | nil => rfl
  | cons one _ ih => rw [List.map_cons,List.map_cons,ih,SameRow.record one]

#print axioms expanded_rows
#print axioms Reads.rows_are
end BaldStage
