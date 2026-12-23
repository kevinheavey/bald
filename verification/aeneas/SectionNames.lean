import OutputSectionHeaders
import FileParts

/-! `.shstrtab`: each section header names a string of the table, which ends with a zero byte. -/
open Aeneas Aeneas.Std Result
namespace SectionNames
open bald_output_section_headers FileParts
set_option linter.unusedSimpArgs false

abbrev Section := bald_layout_merge_types.OutputSection
abbrev Id := bald_layout_merge_types.OutputSectionId

/-- The string at this offset. -/
def NameAt (bytes : List Std.U8) (offset : Nat) (spelt : List Std.U8) : Prop :=
  offset + spelt.length < bytes.length ∧ (bytes.drop offset).take (spelt.length + 1) = spelt ++ [0#u8]

theorem NameAt.more {b : List Std.U8} {o n} (h : NameAt b o n) (c : List Std.U8) : NameAt (b ++ c) o n := by
  obtain ⟨lt,is⟩ := h
  refine ⟨by rw [List.length_append]; omega,?_⟩
  rw [List.drop_append_of_le_length (by omega),List.take_append_of_le_length (by rw [List.length_drop]; omega),is]

theorem push_byte (v : alloc.vec.Vec Std.U8) (x : Std.U8) (h : v.val.length < Std.Usize.max) :
    ∃ w, alloc.vec.Vec.push v x = ok w ∧ w.val = v.val ++ [x] := by
  simpa using Straight.result (alloc.vec.Vec.push_spec v x (by scalar_tac))

theorem extend (v : alloc.vec.Vec Std.U8) (s : Slice Std.U8) (h : v.val.length + s.val.length ≤ Std.Usize.max) :
    ∃ w, alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s = ok w ∧ w.val = v.val ++ s.val := by
  obtain ⟨w,run,is⟩ := Straight.result (alloc.vec.Vec.extend_from_slice_spec core.clone.CloneU8 v s (fun _ _ => rfl) (by simpa using h))
  exact ⟨w,run,by simpa using is⟩

theorem add (bytes : alloc.vec.Vec Std.U8) (n : Slice Std.U8) (h : bytes.val.length + n.val.length + 1 < 2 ^ 32) :
    ∃ o v, add_name bytes n = ok (o,v) ∧ o.val = bytes.val.length ∧ v.val = bytes.val ++ (n.val ++ [0#u8]) ∧
      NameAt v.val o.val n.val := by
  obtain ⟨a,run1,va⟩ := extend bytes n (by scalar_tac)
  obtain ⟨b,run2,vb⟩ := push_byte a 0#u8 (by rw [va,List.length_append]; scalar_tac)
  have at_ : (UScalar.cast .U32 (alloc.vec.Vec.len bytes)).val = bytes.val.length := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by simp; omega)
  have all : b.val = bytes.val ++ (n.val ++ [0#u8]) := by rw [vb,va,List.append_assoc]
  refine ⟨_,b,by unfold add_name; simp only [lift,bind_ok,run1,run2],at_,all,?_⟩
  rw [at_,all]
  exact ⟨by simp,by simp⟩

theorem add_when (needed : Bool) (bytes : alloc.vec.Vec Std.U8) (n : Slice Std.U8)
    (h : bytes.val.length + n.val.length + 1 < 2 ^ 32) :
    ∃ o v x, add_if needed bytes n = ok (o,v) ∧ v.val = bytes.val ++ x ∧ x.length ≤ n.val.length + 1 ∧ o.isSome = needed ∧
      ∀ i, o = some i → NameAt v.val i.val n.val := by
  unfold add_if
  cases needed with
  | false => exact ⟨none,bytes,[],by simp,by simp,by simp,rfl,by simp⟩
  | true =>
    obtain ⟨o,v,run,_,is,named⟩ := add bytes n h
    refine ⟨some o,v,_,by simp only [run,bind_ok,uncurry_apply_pair,ite_true],is,by simp,rfl,?_⟩
    rintro i ⟨⟩
    exact named

/-- The bytes that the names of these sections take. -/
def room (outs : List Section) (order : List Id) : Nat :=
  (order.map fun id => ((outs[(UScalar.val (ty := .U32) id)]?.map fun s => s.«name».val.length).getD 0) + 1).sum

/-- The table has the name of each output section at the offset for its position. -/
structure Named (outs : List Section) (order : List Id) (sy : Bool) (n : bald_output_section_headers.SectionNames) : Prop where
  outputs : List.Forall₂ (fun (id : Id) (o : Std.U32) => ∃ s, outs[(UScalar.val (ty := .U32) id)]? = some s ∧ NameAt n.bytes.val o.val s.«name».val)
    order n.offsets.val
  symtab : n.symtab.isSome = sy ∧ n.strtab.isSome = sy ∧ n.symtab_shndx.isSome = (sy && decide (0xff00 ≤ order.length))
  tables : ∀ o, n.symtab = some o ∨ n.strtab = some o ∨ n.symtab_shndx = some o ∨ n.shstrtab = o → ∃ s, NameAt n.bytes.val o.val s
  size : n.bytes.val.length ≤ room outs order + 48
  small : 0 < n.bytes.val.length

theorem names (outs : Slice Section) (order : Slice Id) (sy : Bool)
    (valid : ∀ id ∈ order.val, (UScalar.val (ty := .U32) id) < outs.val.length) (small : room outs.val order.val + 48 < 2 ^ 32) :
    ∃ n, section_names outs order sy = ok n ∧ Named outs.val order.val sy n := by
  have grow (k : Nat) (id : Id) (h : order.val[k]? = some id) :
      room outs.val (order.val.take (k+1)) = room outs.val (order.val.take k) + (outs.val[(UScalar.val (ty := .U32) id)]?.map fun s => s.«name».val.length).getD 0 + 1 := by
    rw [List.take_add_one,h]
    simp [room]
    omega
  have part (k : Nat) : room outs.val (order.val.take k) ≤ room outs.val order.val := by
    have split_ := congrArg (room outs.val) (List.take_append_drop k order.val)
    unfold room at split_ ⊢
    rw [List.map_append,List.sum_append] at split_
    omega
  have loop_ : ∃ r : alloc.vec.Vec Std.U8 × alloc.vec.Vec Std.U32,
      section_names_loop ⟨order,0⟩ outs (alloc.slice.Slice.into_vec (Array.to_slice (Array.make 1#usize [0#u8])))
        (alloc.vec.Vec.with_capacity Std.U32 (Slice.len outs)) = ok r ∧
      List.Forall₂ (fun (id : Id) (o : Std.U32) => ∃ s, outs.val[(UScalar.val (ty := .U32) id)]? = some s ∧ NameAt r.1.val o.val s.«name».val)
        order.val r.2.val ∧ r.1.val.length = room outs.val order.val + 1 := by
    unfold section_names_loop
    refine sweep order _ (fun i (b : alloc.vec.Vec Std.U8 × alloc.vec.Vec Std.U32) => (i,b.1,b.2))
      (fun k r => List.Forall₂ (fun (id : Id) (o : Std.U32) => ∃ s, outs.val[(UScalar.val (ty := .U32) id)]? = some s ∧ NameAt r.1.val o.val s.«name».val)
        (order.val.take k) r.2.val ∧ r.1.val.length = room outs.val (order.val.take k) + 1) _ ?_ ?_ (_,_)
      ⟨by rw [List.take_zero]; exact .nil,by simp only [List.take_zero,room,List.map_nil,List.sum_nil]; rfl⟩
    · rintro k id ⟨b,os⟩ here ⟨all,size⟩
      have lt := valid id (List.mem_of_getElem? here)
      have wide : (UScalar.cast .Usize (id : Std.U32) : Std.Usize).val = UScalar.val (ty := .U32) id := by simp
      obtain ⟨s,read,is⟩ := Straight.result (Slice.index_usize_spec outs (UScalar.cast .Usize (id : Std.U32)) (by rw [wide]; exact lt))
      have found : outs.val[(UScalar.val (ty := .U32) id)]? = some s := by
        rw [is,List.getElem?_eq_getElem lt]
        simp [wide]
      have more := grow k id here
      rw [found] at more
      simp only [Option.map_some,Option.getD_some] at more
      have top := part (k+1)
      dsimp only at size all
      obtain ⟨o,v,run,_,grown,named⟩ := add b s.«name» (by omega)
      have count := all.length_eq
      have few : os.val.length < Std.Usize.max := by
        rw [← count,List.length_take]
        have := order.property
        have := (List.getElem?_eq_some_iff.mp here).1
        omega
      obtain ⟨w,push,is'⟩ := Straight.result (alloc.vec.Vec.push_spec os o (by scalar_tac))
      have is' : w.val = os.val ++ [o] := by simpa using is'
      refine .inl ⟨(v,w),?_,?_,?_⟩
      · unfold section_names_loop.body
        simp only [next_some here,bind_ok,uncurry_apply_pair,bald_layout_merge_types.OutputSectionId.index,read,run,push]
      · rw [List.take_add_one,here,is']
        refine List.rel_append (all.imp fun _ _ ⟨t,at_,n⟩ => ⟨t,at_,?_⟩) (.cons ⟨s,found,named⟩ .nil)
        rw [grown]
        exact n.more _
      · rw [grown,List.length_append,List.length_append,size,more]
        simp
        omega
    · rintro ⟨b,os⟩ ⟨all,size⟩
      unfold section_names_loop.body
      simp only [next_none,bind_ok,uncurry_apply_pair]
      exact ⟨_,rfl,by rwa [List.take_length] at all,by rwa [List.take_length] at size⟩
  obtain ⟨⟨b0,os⟩,run0,all,size0⟩ := loop_
  dsimp only at all size0
  have text {n : Std.Usize} (a : Std.Array Std.U8 n) : (Array.to_slice a).val.length = n.val := by simp
  obtain ⟨o1,b1,x1,run1,e1,l1,is1,n1⟩ := add_when sy b0 (Array.to_slice (Array.make 7#usize [46#u8,115#u8,121#u8,109#u8,116#u8,97#u8,98#u8]))
    (by rw [text]; simp; omega)
  have s1 : b1.val.length ≤ b0.val.length + 8 := by rw [text] at l1; rw [e1,List.length_append]; simp at l1; omega
  obtain ⟨o2,b2,x2,run2,e2,l2,is2,n2⟩ := add_when sy b1 (Array.to_slice (Array.make 7#usize [46#u8,115#u8,116#u8,114#u8,116#u8,97#u8,98#u8]))
    (by rw [text]; simp; omega)
  have s2 : b2.val.length ≤ b1.val.length + 8 := by rw [text] at l2; rw [e2,List.length_append]; simp at l2; omega
  let many := sy && decide (0xff00 ≤ order.val.length)
  obtain ⟨o3,b3,x3,run3,e3,l3,is3,n3⟩ := add_when many b2 (Array.to_slice (Array.make 13#usize
    [46#u8,115#u8,121#u8,109#u8,116#u8,97#u8,98#u8,95#u8,115#u8,104#u8,110#u8,100#u8,120#u8])) (by rw [text]; simp; omega)
  have s3 : b3.val.length ≤ b2.val.length + 14 := by rw [text] at l3; rw [e3,List.length_append]; simp at l3; omega
  obtain ⟨o4,b4,run4,_,e4,n4⟩ := add b3 (Array.to_slice (Array.make 9#usize [46#u8,115#u8,104#u8,115#u8,116#u8,114#u8,116#u8,97#u8,98#u8]))
    (by rw [text]; simp; omega)
  have s4 : b4.val.length = b3.val.length + 10 := by rw [e4,List.length_append,List.length_append,text]; simp
  have wide : (core.convert.num.FromUsizeU16.from bald_elf_types.SHN_LORESERVE).val = 0xff00 := by
    simp [bald_elf_types.SHN_LORESERVE]
  have flag : (if sy = true then ok (decide (Slice.len order ≥ core.convert.num.FromUsizeU16.from bald_elf_types.SHN_LORESERVE)) else ok false) =
      ok many := by
    have : (Slice.len order ≥ core.convert.num.FromUsizeU16.from bald_elf_types.SHN_LORESERVE) ↔ 0xff00 ≤ order.val.length := by
      change (core.convert.num.FromUsizeU16.from bald_elf_types.SHN_LORESERVE).val ≤ (Slice.len order).val ↔ _
      rw [wide,Slice.len_val]
    cases sy <;> simp [many,this]
  refine ⟨⟨b4,os,o1,o2,o3,o4⟩,?_,⟨?_,⟨is1,is2,is3⟩,?_,by dsimp only; omega,by dsimp only; omega⟩⟩
  · unfold section_names
    simp only [lift,bind_ok,iter,run0,uncurry_apply_pair,run1,run2,flag,run3,run4]
  · refine all.imp fun _ _ ⟨s,at_,n⟩ => ⟨s,at_,?_⟩
    dsimp only
    rw [e4,e3,e2,e1]
    exact (((n.more _).more _).more _).more _
  · obtain ⟨x4,e4'⟩ : ∃ z, b4.val = b3.val ++ z := ⟨_,e4⟩
    rintro o (h | h | h | rfl)
    · have n := (((n1 o h).more x2).more x3).more x4
      rw [← e2,← e3,← e4'] at n
      exact ⟨_,n⟩
    · have n := ((n2 o h).more x3).more x4
      rw [← e3,← e4'] at n
      exact ⟨_,n⟩
    · have n := (n3 o h).more x4
      rw [← e4'] at n
      exact ⟨_,n⟩
    · exact ⟨_,n4⟩

#print axioms names
end SectionNames
