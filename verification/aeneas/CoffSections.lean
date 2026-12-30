import CoffNamed
import CoffRelocs

/-! What Bald has of a section: its header, contents and relocations. -/
open Aeneas Aeneas.Std Result bald_coff
open Stub (field unsigned)
open LinkBytes (bytes)
open Relr.Elf (number)
open CoffDeclare CoffNames CoffRecords
namespace CoffSections
set_option linter.unusedSimpArgs false

/-- `x` is the header at `p`. -/
structure At (data : Slice Std.U8) (p : Nat) (x : bald_coff_types.SectionHeader) : Prop where
  title : x.name.val = field data.val p 8
  extent : x.virtual_size.val = number (bytes data.val) (p+8) 4
  address : x.virtual_address.val = number (bytes data.val) (p+12) 4
  size : x.size_of_raw_data.val = number (bytes data.val) (p+16) 4
  place_ : x.pointer_to_raw_data.val = number (bytes data.val) (p+20) 4
  relocations : x.pointer_to_relocations.val = number (bytes data.val) (p+24) 4
  count : x.number_of_relocations.val = number (bytes data.val) (p+32) 2
  flags : x.characteristics.val = number (bytes data.val) (p+36) 4

theorem headers_exact {data : Slice Std.U8} {first n : Std.Usize} {c : Sections}
    (run : bald_coff_index.section_headers.SectionHeaders.read data first n = ok (some c)) :
    c.list.length = n.val ∧ ∀ i x, c.list[i]? = some x → At data (first.val+40*i) x := by
  unfold bald_coff_index.section_headers.SectionHeaders.read at run
  simp only [Result.ok.injEq] at run
  split at run
  · rename_i room
    cases run
    refine ⟨by simp [Sections.list],fun i x at_ => ?_⟩
    have lt : i < n.val := by
      have := (List.getElem?_eq_some_iff.mp at_).1
      simpa [Sections.list] using this
    have here (k : Nat) (hk : k < 40) : data.val[first.val+40*i+k]? = some (data.val.getD (first.val+40*i+k) 0#u8) := by
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by omega)]; rfl
    simp only [Sections.list,Slice.from_val,List.getElem?_map,List.getElem?_range lt,Option.map_some,Option.some.injEq] at at_
    subst at_
    have word (k : Nat) (hk : k+3 < 40) := number4 (here k (by omega)) (here (k+1) (by omega)) (here (k+2) (by omega)) (here (k+3) (by omega))
    have half (k : Nat) (hk : k+1 < 40) := number2 (here k (by omega)) (here (k+1) (by omega))
    refine ⟨?_,word 8 (by decide),word 12 (by decide),word 16 (by decide),word 20 (by decide),word 24 (by decide),half 32 (by decide),word 36 (by decide)⟩
    apply List.ext_getElem?
    intro k
    rw [field,List.getElem?_take,List.getElem?_drop]
    by_cases hk : k < 8
    · rw [ite_eq_left hk,here k (by omega)]
      interval_cases k <;> rfl
    · rw [ite_eq_right hk]
      exact List.getElem?_eq_none (by simp; omega)
  · cases run

/-- **The contents are those of the Lean linker.** -/
theorem data_exact {data : Slice Std.U8} {obj : CoffObject} {p : Nat} {x : bald_coff_types.SectionHeader} (is : obj.data = data) (at_ : At data p x)
    {d : ByteArray} (lean : (if PeLink.hasFlag (number (bytes data.val) (p+36) 4) 0x80 || number (bytes data.val) (p+20) 4 == 0 then pure .empty else
      CoreLink.slice (bytes data.val) (number (bytes data.val) (p+20) 4) (number (bytes data.val) (p+16) 4)) = Except.ok d) :
    ∃ s, CoffObject.section_data obj x = ok s ∧ bytes s.val = d := by
  have wide (x : Std.U32) : (UScalar.cast .Usize x : Std.Usize).val = x.val := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le x.bv.isLt (Nat.pow_le_pow_right (by decide) (by have := System.Platform.numBits_eq; simp [UScalarTy.numBits])))
  have virtual : (x.characteristics &&& bald_coff_types.IMAGE_SCN_CNT_UNINITIALIZED_DATA != 0#u32) = PeLink.hasFlag (number (bytes data.val) (p+36) 4) 0x80 := by
    unfold PeLink.hasFlag
    rw [← at_.flags,Bool.eq_iff_iff,bne_iff_ne,bne_iff_ne]
    have : (x.characteristics &&& bald_coff_types.IMAGE_SCN_CNT_UNINITIALIZED_DATA).val = x.characteristics.val &&& 0x80 := by
      rw [UScalar.val_and]; simp [bald_coff_types.IMAGE_SCN_CNT_UNINITIALIZED_DATA]
    rw [← this]
    exact not_congr ⟨fun e => by rw [e]; rfl,fun e => UScalar.eq_of_val_eq e⟩
  have empty : bytes (Std.Array.empty Std.U8).to_slice.val = .empty := by
    have : (Std.Array.empty Std.U8).to_slice.val = [] := by simp; rfl
    rw [this]; rfl
  unfold CoffObject.section_data section_bytes
  simp only [lift,is,virtual,bind_ok,bind_tc_ok]
  rw [← at_.place_,← at_.size] at lean
  by_cases z : PeLink.hasFlag (number (bytes data.val) (p+36) 4) 0x80 = true
  · simp only [z,Bool.true_or,ite_true] at lean ⊢
    cases lean
    exact ⟨_,rfl,empty⟩
  have z : PeLink.hasFlag (number (bytes data.val) (p+36) 4) 0x80 = false := by simpa using z
  by_cases none_ : x.pointer_to_raw_data = 0#u32
  · simp only [z,none_,Bool.false_eq_true,ite_false,ite_true] at lean ⊢
    have : d = .empty := by cases lean; rfl
    exact ⟨_,rfl,by rw [this]; exact empty⟩
  · have other : (x.pointer_to_raw_data.val == 0) = false := by
      rw [beq_eq_false_iff_ne]; exact fun e => none_ (UScalar.eq_of_val_eq e)
    simp only [z,other,none_,Bool.or_self,Bool.false_eq_true,ite_false] at lean ⊢
    obtain ⟨room,rfl⟩ := CoreLink.slice_ok lean
    rw [LinkBytes.bytes_size] at room
    obtain ⟨s,run,sv⟩ := slice_at data (UScalar.cast .Usize x.pointer_to_raw_data) (UScalar.cast .Usize x.size_of_raw_data) (by rw [wide,wide]; exact room)
    refine ⟨s,by simp only [run,core.option.Option.unwrap_or,bind_ok,bind_tc_ok],?_⟩
    rw [sv,wide,wide,LinkFields.bytes_extract]

/-! ### Relocations -/

/-- `r` is the record at `q`. -/
structure Record (data : Slice Std.U8) (q : Nat) (r : bald_coff_types.Reloc) : Prop where
  offset : r.virtual_address.val = number (bytes data.val) q 4
  symbol : (show Std.U32 from r.symbol).val = number (bytes data.val) (q+4) 4
  kind : r.rtype.val = number (bytes data.val) (q+8) 2

theorem record_exact {data : Slice Std.U8} {q : Nat} (a : Std.Array Std.U8 10#usize) (is : a.val = field data.val q 10) :
    ∃ r, bald_coff_types.RelocationTable.iter.closure.Insts.CoreOpsFunctionFnMutTupleShared0ArrayU810Reloc.call_mut () a = ok (r,()) ∧ Record data q r := by
  have len : a.to_slice.len = 10#usize := UScalar.eq_of_val_eq (by simp)
  obtain ⟨r,made,rb⟩ : ∃ r : bald_binary_read.FixedRecord 10#usize, bald_binary_read.FixedRecord.new 10#usize a.to_slice = ok (some r) ∧ r.bytes.val = field data.val q (10#usize : Std.Usize).val := by
    refine ⟨⟨.from a.to_slice.val (by simp)⟩,?_,by simpa using is⟩
    unfold bald_binary_read.FixedRecord.new
    simp [core.option.Try.branch,core.array.TryFromSharedArraySlice.try_from,len,core.result.Result.ok]
  obtain ⟨v0,r0,a0⟩ := u32_at rb 0#usize (by decide) (by decide)
  obtain ⟨v4,r4,a4⟩ := u32_at rb 4#usize (by decide) (by decide)
  obtain ⟨v8,r8,a8⟩ := u16_at rb 8#usize (by decide) (by decide)
  simp only [UScalar.ofNatCore_val_eq,Nat.add_zero] at a0 a4 a8
  refine ⟨⟨v0,v4,v8⟩,?_,a0,a4,a8⟩
  unfold bald_coff_types.RelocationTable.iter.closure.Insts.CoreOpsFunctionFnMutTupleShared0ArrayU810Reloc.call_mut bald_coff_types.RelocationRecord.decode
  simp only [lift,made,core.option.Option.expect,ofOption,r0,r4,r8,bald_coff_types.SymbolId.from_u32,bind_ok,bind_tc_ok]

theorem relocs_exact {data : Slice Std.U8} {obj : CoffObject} {p first n : Nat} {i : Std.Usize} {x : bald_coff_types.SectionHeader} (is : obj.data = data)
    (here : (Sections.list obj.sections)[i.val]? = some x) (at_ : At data p x)
    (lean : PeLink.relocations (bytes data.val) p (number (bytes data.val) (p+36) 4) = .ok (first,n)) (room : n = 0 ∨ first ≠ 0 ∧ first+10*n ≤ data.val.length) :
    ∃ it rs, CoffObject.relocs obj i = ok it ∧
      (core.iter.traits.iterator.IteratorMap (core.iter.traits.iterator.IteratorSliceIter (Std.Array Std.U8 10#usize))
        bald_coff_types.RelocationTable.iter.closure.Insts.CoreOpsFunctionFnMutTupleShared0ArrayU810Reloc).Yields it rs ∧
      rs.length = n ∧ ∀ k r, rs[k]? = some r → Record data (first+10*k) r := by
  obtain ⟨t,parsed,small,enough,tail_⟩ := CoffRelocs.parse_exact ⟨at_.relocations,at_.count,at_.flags⟩ lean room
  obtain ⟨v,view,lv⟩ := deref_ok obj.sections
  rw [← lv] at here
  obtain ⟨y,r1,yv⟩ := Straight.result (Slice.index_usize_spec v i (List.getElem?_eq_some_iff.mp here).1)
  have : y = x := by rw [yv]; exact (List.getElem?_eq_some_iff.mp here).2
  subst this
  have len : (field data.val first (10*n)).length = 10*n := by
    rw [field,List.length_take,List.length_drop]; omega
  have long : t.bytes.val.length = 10*t.first_real.val+10*n := by
    have := congrArg List.length tail_
    rw [List.length_drop,len] at this; omega
  obtain ⟨c,rest,chunks,count,each⟩ : ∃ (c : Slice (Std.Array Std.U8 10#usize)) (rest : Slice Std.U8), core.slice.Slice.as_chunks 10#usize t.bytes = ok (c,rest) ∧
      c.val.length = t.first_real.val+n ∧ ∀ k a, c.val[k]? = some a → a.val = field t.bytes.val (10*k) 10 := by
    unfold core.slice.Slice.as_chunks
    rw [ite_eq_right (by simp)]
    refine ⟨_,_,rfl,?_,fun k a at_ => ?_⟩
    · simp only [Slice.from_val,List.length_ofFn,UScalar.ofNatCore_val_eq]; omega
    · simp only [Slice.from_val,List.getElem?_ofFn] at at_
      split at at_
      · have at_ := Option.some.inj at_
        rw [← at_]
        simp [field,Nat.mul_comm]
      · cases at_
  have wide : (UScalar.cast .Usize t.first_real : Std.Usize).val = t.first_real.val := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le t.first_real.bv.isLt (Nat.pow_le_pow_right (by decide) (by have := System.Platform.numBits_eq; simp [UScalarTy.numBits])))
  obtain ⟨u,cut_,uv⟩ : ∃ u : Slice (Std.Array Std.U8 10#usize), core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice (Std.Array Std.U8 10#usize)) c
      ⟨UScalar.cast .Usize t.first_real⟩ = ok u ∧ u.val = c.val.drop t.first_real.val := by
    refine ⟨c.drop (UScalar.cast .Usize t.first_real),?_,by rw [← wide]; simp⟩
    change core.slice.index.SliceIndexRangeFromUsizeSlice.index _ _ = _
    unfold core.slice.index.SliceIndexRangeFromUsizeSlice.index
    exact ite_eq_left (by show _ ≤ c.val.length; rw [wide]; omega)
  have item (k : Nat) (a : Std.Array Std.U8 10#usize) (at_ : u.val[k]? = some a) : a.val = field data.val (first+10*k) 10 := by
    have lt : k < n := by have := (List.getElem?_eq_some_iff.mp at_).1; rw [uv,List.length_drop] at this; omega
    rw [uv,List.getElem?_drop] at at_
    rw [each _ _ at_]
    have : field t.bytes.val (10*(t.first_real.val+k)) 10 = field (t.bytes.val.drop (10*t.first_real.val)) (10*k) 10 := by
      simp only [field,List.drop_drop]; congr 2; ring
    rw [this,tail_]
    simp only [field,List.drop_take,List.drop_drop,List.take_take]
    congr 1; omega
  classical
  let g (a : Std.Array Std.U8 10#usize) : bald_coff_types.Reloc := if h : ∃ q, a.val = field data.val q 10 then (record_exact a h.choose_spec).choose else ⟨0#u32,0#u32,0#u16⟩
  have call : ∀ a ∈ u.val, bald_coff_types.RelocationTable.iter.closure.Insts.CoreOpsFunctionFnMutTupleShared0ArrayU810Reloc.call_mut () a = ok (g a,()) := by
    intro a ha
    obtain ⟨k,hk⟩ := List.getElem?_of_mem ha
    have h : ∃ q, a.val = field data.val q 10 := ⟨_,item k a hk⟩
    have := (record_exact a h.choose_spec).choose_spec.1
    have ga : g a = (record_exact a h.choose_spec).choose := dite_eq_left h
    rw [ga]; exact this
  refine ⟨⟨⟨u,0⟩,()⟩,u.val.map g,?_,CoffTable.mapped (.ofSlice u 0) _ _ g call,by rw [List.length_map,uv,List.length_drop]; omega,fun k r at_ => ?_⟩
  · unfold CoffObject.relocs bald_coff_types.RelocationTable.iter
    simp only [view,r1,is,parsed,bald_coff_types.RelocationTable.empty,core.result.Result.unwrap_or,lift,chunks,cut_,core.slice.Slice.iter,
      core.iter.traits.iterator.Iterator.map.default,bind_ok,bind_tc_ok,uncurry_apply_pair]
  · rw [List.getElem?_map] at at_
    cases hk : u.val[k]? with
    | none => rw [hk] at at_; cases at_
    | some a =>
      rw [hk] at at_
      have at_ : g a = r := Option.some.inj at_
      obtain ⟨r',run,rec⟩ := record_exact a (item k a hk)
      have := (call a (List.mem_of_getElem? hk)).symm.trans run
      have : g a = r' := by simpa using this
      rw [← at_,this]; exact rec

#print axioms headers_exact
#print axioms data_exact
#print axioms relocs_exact
#print axioms record_exact
end CoffSections
