import SectionPlan

/-! Exact length of the ordinary directory's string table. The bound in
SectionNames.Named allows the extended-index name and both optional tables.
Here the actual section_names loop determines the length before alignment. -/
open Aeneas Aeneas.Std Result
namespace DriverHeaderShape
open bald_output_section_headers FileParts
open SectionNames (Section Id room add)

private theorem collected (xs : Slice Section) (ids : Slice Id)
    (valid : ∀ i ∈ ids.val, SectionRows.number i < xs.val.length)
    (short : room xs.val ids.val + 48 < 2^32) :
    ∃ pair, section_names_loop ⟨ids,0⟩ xs
        (alloc.slice.Slice.into_vec (Array.to_slice (Array.make 1#usize [0#u8])))
        (alloc.vec.Vec.with_capacity Std.U32 (Slice.len xs)) = ok pair ∧
      pair.1.val.length = 1 + room xs.val ids.val ∧ pair.2.val.length = ids.val.length := by
  unfold section_names_loop
  refine sweep ids _ (fun it (p : alloc.vec.Vec Std.U8 × alloc.vec.Vec Std.U32) => (it,p.1,p.2))
    (fun k p => p.1.val.length = 1 + room xs.val (ids.val.take k) ∧ p.2.val.length = k)
    _ ?_ ?_ (_,_) ⟨by rw [List.take_zero]; rfl,rfl⟩
  · rintro k i ⟨buf,offsets⟩ here ⟨len,count⟩
    dsimp only at len count
    have lt := valid i (List.mem_of_getElem? here)
    obtain ⟨s,read,eq⟩ := Straight.result (Slice.index_usize_spec xs
      (UScalar.cast .Usize (i : Std.U32)) (by rw [SectionRows.usize]; exact lt))
    have found : xs.val[SectionRows.number i]? = some s := by
      rw [eq,List.getElem?_eq_getElem lt]
      simp [SectionRows.number]
    have grow : room xs.val (ids.val.take (k+1)) =
        room xs.val (ids.val.take k) + s.name.val.length + 1 := by
      rw [List.take_add_one,here]
      unfold SectionRows.number at found
      simp [room,found,Nat.add_assoc]
    have top := congrArg (room xs.val) (List.take_append_drop (k+1) ids.val)
    rw [show ∀ a b, room xs.val (a ++ b) = room xs.val a + room xs.val b
      from fun a b => by simp [room],grow] at top
    obtain ⟨o,b,append,_,bytes,_⟩ := add buf s.name (by omega)
    have few : offsets.val.length < Std.Usize.max := by
      have := ids.property
      have := (List.getElem?_eq_some_iff.mp here).1
      omega
    obtain ⟨v,push,is⟩ := Straight.result (alloc.vec.Vec.push_spec offsets o (by scalar_tac))
    have values : v.val = offsets.val ++ [o] := by simpa using is
    refine .inl ⟨(b,v),?_,?_,?_⟩
    · unfold section_names_loop.body
      simp only [next_some here,bind_ok,uncurry_apply_pair,
        bald_layout_merge_types.OutputSectionId.index,read,append,push]
    · simp only [bytes,List.length_append,List.length_cons,List.length_nil,grow]
      omega
    · simp [values,count]
  · rintro ⟨b,v⟩ ⟨len,count⟩
    unfold section_names_loop.body
    simp only [next_none,bind_ok,uncurry_apply_pair]
    exact ⟨_,rfl,by rwa [List.take_length] at len,count⟩

private theorem optional (flag : Bool) (buf : alloc.vec.Vec Std.U8) (s : Slice Std.U8)
    (fit : buf.val.length + s.val.length + 1 < 2^32) :
    ∃ o b, add_if flag buf s = ok (o,b) ∧
      b.val.length = buf.val.length + (if flag then s.val.length + 1 else 0) := by
  cases flag
  · exact ⟨none,buf,by simp [add_if],rfl⟩
  · obtain ⟨o,b,call,_,bytes,_⟩ := add buf s fit
    exact ⟨some o,b,by simp only [add_if,ite_true,call,bind_ok,uncurry_apply_pair],by simp [bytes]⟩

theorem nameBytes (xs : Slice Section) (ids : Slice Id) (tables : Bool)
    (valid : ∀ i ∈ ids.val, SectionRows.number i < xs.val.length)
    (short : room xs.val ids.val + 48 < 2^32) (few : ids.val.length < 0xff00) :
    ∃ n, section_names xs ids tables = ok n ∧
      n.bytes.val.length = room xs.val ids.val + (if tables then 27 else 11) ∧
      n.symtab_shndx = none := by
  obtain ⟨⟨b0,os⟩,initial,len,_⟩ := collected xs ids valid short
  dsimp only at len
  have text {k : Std.Usize} (a : Std.Array Std.U8 k) : (Array.to_slice a).val.length = k.val := by simp
  obtain ⟨o1,b1,r1,l1⟩ := optional tables b0
    (Array.to_slice (Array.make 7#usize [46#u8,115#u8,121#u8,109#u8,116#u8,97#u8,98#u8]))
    (by rw [text]; simp; omega)
  rw [text] at l1
  obtain ⟨o2,b2,r2,l2⟩ := optional tables b1
    (Array.to_slice (Array.make 7#usize [46#u8,115#u8,116#u8,114#u8,116#u8,97#u8,98#u8]))
    (by rw [text]; simp; cases tables <;> simp at l1 <;> omega)
  rw [text] at l2
  obtain ⟨o,b,r,_,bytes,_⟩ := add b2
    (Array.to_slice (Array.make 9#usize [46#u8,115#u8,104#u8,115#u8,116#u8,114#u8,116#u8,97#u8,98#u8]))
    (by rw [text]; simp; cases tables <;> simp at l1 l2 <;> omega)
  have narrow : (if tables = true then ok (decide (Slice.len ids ≥
      core.convert.num.FromUsizeU16.from bald_elf_types.SHN_LORESERVE)) else ok false) = ok false := by
    have small : ¬ Slice.len ids ≥ core.convert.num.FromUsizeU16.from bald_elf_types.SHN_LORESERVE := by
      change ¬ (core.convert.num.FromUsizeU16.from bald_elf_types.SHN_LORESERVE).val ≤ (Slice.len ids).val
      simpa [bald_elf_types.SHN_LORESERVE] using few
    simp [small]
  refine ⟨⟨b,os,o1,o2,none,o⟩,?_,?_,rfl⟩
  · unfold section_names
    simp only [lift,bind_ok,iter,initial,uncurry_apply_pair,r1,r2,narrow]
    simp only [add_if,Bool.false_eq_true,ite_false,bind_ok,uncurry_apply_pair,r]
  · dsimp only
    rw [bytes,List.length_append,List.length_append,text]
    cases tables <;> simp at l1 l2 ⊢ <;> omega

#print axioms nameBytes
end DriverHeaderShape
