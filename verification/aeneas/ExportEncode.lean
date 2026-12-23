import ExportWrites

/-! The whole export writer. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_export
open PeBytes (raw)
open PeStore (store)
open PeParts
open ExportWrites
namespace ExportEncode
set_option linter.unusedSimpArgs false

section
variable {N : Type} (f : N → Slice Std.U8)

/-- A count as 32 bits. -/
theorem count_ok (n : Std.Usize) : ∃ r, core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from n = ok r ∧
    match r with
    | .Ok v => v.val = n.val
    | .Err _ => 2^32 ≤ n.val := by
  unfold core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from core.num.tryFromUScalar
  split <;> rename_i h
  · refine ⟨_,rfl,?_⟩
    have h' := UScalar.cast_inBounds_spec (src_ty := .Usize) (tgt_ty := .U32) n (by scalar_tac)
    simp only [lift, WP.spec_ok] at h'
    exact h'
  · exact ⟨_,rfl,by simp only; scalar_tac⟩

private theorem shift (x y : Std.Usize) {w : Nat} (is : y.val = w) (h : x.val+w ≤ Std.Usize.max) :
    ∃ z, x + y = ok z ∧ Std.Usize.wrapping_add x y = z ∧ z.val = x.val+w := by
  rw [← is] at h ⊢; exact Straight.plusSize x y h

/-- Everything that `encode` does. -/
theorem encode_run (inst : core.convert.AsRef N (Slice Std.U8)) (hf : ∀ n, inst.as_ref n = ok (f n))
    (ed : Edata N) (rva : Std.U64) (addresses : Slice Std.U32)
    (each : addresses.val.length = ed.functions.val.length) :
    ∃ r, encode inst ed rva addresses = ok r ∧
      match r with
      | .Ok out => raw out.val = run into (List.replicate ed.size.val 0) (written false (table f rva ed addresses.val)) ∧
          out.val.length = ed.size.val
      | .Err _ => ¬ Room f rva ed := by
  unfold encode
  obtain ⟨r1,run1,post1⟩ := count_ok (alloc.vec.Vec.len ed.functions)
  obtain ⟨r2,run2,post2⟩ := count_ok (alloc.vec.Vec.len ed.names)
  obtain ⟨top,istop⟩ : ∃ n : Std.Usize, n.val = 2^32-1 := ⟨Usize.ofNat (2^32-1) (by scalar_tac),by simp⟩
  obtain ⟨r3,run3,post3⟩ := usize_of ed.size top
  simp only [run1,bind_ok]
  cases r1 with
  | Err e => exact ⟨_,rfl,fun h => by have := h.functions_small; change 2^32 ≤ ed.functions.val.length at post1; omega⟩
  | Ok count =>
  replace post1 : count.val = ed.functions.val.length := post1
  simp only [run2,bind_ok]
  cases r2 with
  | Err e => exact ⟨_,rfl,fun h => by have := h.names_small; change 2^32 ≤ ed.names.val.length at post2; omega⟩
  | Ok named =>
  replace post2 : named.val = ed.names.val.length := post2
  simp only [run3,bind_ok]
  cases r3 with
  | Err e => exact ⟨_,rfl,fun h => by have := h.small; simp only at post3; omega⟩
  | Ok size =>
  simp only at post3
  obtain ⟨r4,run4,post4⟩ := ExportStore.range_ok ed.dir_off 40#usize size (toStr "directory")
  simp only [run4,bind_ok]
  cases r4 with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,PeBytes.fails]
    exact ⟨_,rfl,fun h => by have := h.directory; change size.val < ed.dir_off.val+40 at post4; omega⟩
  | Ok dir =>
  obtain ⟨isdir,roomdir⟩ := post4
  replace roomdir : ed.dir_off.val+40 ≤ size.val := roomdir
  obtain ⟨r5,run5,post5⟩ := ExportStore.rva_ok rva ed.dllname_off (toStr "DLL name")
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,run5]
  cases r5 with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,PeBytes.fails]
    exact ⟨_,rfl,fun h => by have := h.library.2; simp only at post5; omega⟩
  | Ok v1 =>
  simp only at post5
  obtain ⟨r6,run6,post6⟩ := ExportStore.rva_ok rva ed.eat_off (toStr "address table")
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,run6]
  cases r6 with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,PeBytes.fails]
    exact ⟨_,rfl,fun h => by have := h.rows.2; simp only at post6; omega⟩
  | Ok v2 =>
  simp only at post6
  obtain ⟨r7,run7,post7⟩ := ExportStore.rva_ok rva ed.nameptr_off (toStr "name-pointer table")
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,run7]
  cases r7 with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,PeBytes.fails]
    exact ⟨_,rfl,fun h => by have := h.pointers.2; simp only at post7; omega⟩
  | Ok v3 =>
  simp only at post7
  obtain ⟨r8,run8,post8⟩ := ExportStore.rva_ok rva ed.ord_off (toStr "ordinal table")
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,run8]
  cases r8 with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,PeBytes.fails]
    exact ⟨_,rfl,fun h => by have := h.ordinals.2; simp only at post8; omega⟩
  | Ok v4 =>
  simp only at post8
  obtain ⟨r9,run9,post9⟩ := ExportStore.rows_ok ed.eat_off (alloc.vec.Vec.len ed.functions) 4#usize size (toStr "address table")
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,run9]
  cases r9 with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,PeBytes.fails]
    exact ⟨_,rfl,fun h => by
      have := h.rows.1; change size.val < ed.eat_off.val+ed.functions.val.length*4 at post9; omega⟩
  | Ok eat =>
  obtain ⟨iseat,roomeat⟩ := post9
  replace roomeat : ed.eat_off.val+ed.functions.val.length*4 ≤ size.val := roomeat
  obtain ⟨r10,run10,post10⟩ := ExportStore.rows_ok ed.nameptr_off (alloc.vec.Vec.len ed.names) 4#usize size (toStr "name-pointer table")
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,run10]
  cases r10 with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,PeBytes.fails]
    exact ⟨_,rfl,fun h => by
      have := h.pointers.1; change size.val < ed.nameptr_off.val+ed.names.val.length*4 at post10; omega⟩
  | Ok pointers =>
  obtain ⟨ispointers,roompointers⟩ := post10
  replace roompointers : ed.nameptr_off.val+ed.names.val.length*4 ≤ size.val := roompointers
  obtain ⟨r11,run11,post11⟩ := ExportStore.rows_ok ed.ord_off (alloc.vec.Vec.len ed.names) 2#usize size (toStr "ordinal table")
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,run11]
  cases r11 with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,PeBytes.fails]
    exact ⟨_,rfl,fun h => by
      have := h.ordinals.1; change size.val < ed.ord_off.val+ed.names.val.length*2 at post11; omega⟩
  | Ok ordinals =>
  obtain ⟨isordinals,roomordinals⟩ := post11
  replace roomordinals : ed.ord_off.val+ed.names.val.length*2 ≤ size.val := roomordinals
  have cap : size.val ≤ Std.Usize.max := by scalar_tac
  obtain ⟨b0,make,zero⟩ := empty size
  have len0 : b0.slice.val.length = size.val := by
    change b0.val.length = _; rw [← PeBytes.raw_length,zero]; simp
  obtain ⟨k1,add1,wadd1,isk1⟩ := shift dir 12#usize (w := 12) rfl (by omega)
  obtain ⟨b1,put1,are1,len1⟩ := ExportStore.put32 b0.slice k1 v1 (by omega)
  obtain ⟨k2,add2,wadd2,isk2⟩ := shift dir 16#usize (w := 16) rfl (by omega)
  obtain ⟨b2,put2,are2,len2⟩ := ExportStore.put32 b1 k2 (core.convert.num.FromU32U16.from ed.base_ordinal) (by omega)
  obtain ⟨k3,add3,wadd3,isk3⟩ := shift dir 20#usize (w := 20) rfl (by omega)
  obtain ⟨b3,put3,are3,len3⟩ := ExportStore.put32 b2 k3 count (by omega)
  obtain ⟨k4,add4,wadd4,isk4⟩ := shift dir 24#usize (w := 24) rfl (by omega)
  obtain ⟨b4,put4,are4,len4⟩ := ExportStore.put32 b3 k4 named (by omega)
  obtain ⟨k5,add5,wadd5,isk5⟩ := shift dir 28#usize (w := 28) rfl (by omega)
  obtain ⟨b5,put5,are5,len5⟩ := ExportStore.put32 b4 k5 v2 (by omega)
  obtain ⟨k6,add6,wadd6,isk6⟩ := shift dir 32#usize (w := 32) rfl (by omega)
  obtain ⟨b6,put6,are6,len6⟩ := ExportStore.put32 b5 k6 v3 (by omega)
  obtain ⟨k7,add7,wadd7,isk7⟩ := shift dir 36#usize (w := 36) rfl (by omega)
  obtain ⟨b7,put7,are7,len7⟩ := ExportStore.put32 b6 k7 v4 (by omega)
  have slice : core.slice.Slice.iter ed.functions.deref = ok ⟨ed.functions.deref,0⟩ := rfl
  have number (i : core.slice.iter.Iter (Option (FunctionPlan N))) :
      core.iter.traits.iterator.Iterator.enumerate.trait_default
        (core.iter.traits.iterator.IteratorSliceIter (Option (FunctionPlan N))) i = ok ⟨i,0#usize⟩ := rfl
  have len : (⟨b7⟩ : alloc.vec.Vec Std.U8).val.length = size.val := by change b7.val.length = _; omega
  obtain ⟨r,go,post⟩ := functions_run f inst hf ed rva addresses eat pointers ordinals ⟨b7⟩ iseat ispointers isordinals
    (by rw [len]; omega) (by rw [len]; omega) (by rw [len]; omega) (by omega) each
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,make,ExportStore.whole_mut,uncurry_apply_pair,lift,
    add1,wadd1,put1,add2,wadd2,put2,add3,wadd3,put3,add4,wadd4,put4,
    add5,wadd5,put5,add6,wadd6,put6,add7,wadd7,put7,slice,number,go]
  refine ⟨r,rfl,?_⟩
  have done : Did (Room f rva ed) b0.val (directoryParts rva ed ++ (rows rva ed addresses.val ++ tail f rva ed)) r := by
    refine Did.after ?_ (len.trans len0.symm) post
    change raw b7.val = _
    have wide : (core.convert.num.FromU32U16.from ed.base_ordinal).val = ed.base_ordinal.val := by
      simp
    rw [are7,are6,are5,are4,are3,are2,are1,isk1,isk2,isk3,isk4,isk5,isk6,isk7,isdir,post1,post2,post5,post6,post7,post8,wide]
    simp [directoryParts,written,run,into]
    rfl
  cases r with
  | Err e => exact done
  | Ok out =>
    refine ⟨by rw [done.1,zero,post3]; rfl,by rw [done.2]; exact len0.trans post3⟩

#print axioms encode_run

end
end ExportEncode
