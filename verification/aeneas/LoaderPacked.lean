import LoaderIplt

/-! The packed table of relocations in the file (`write_relr` in `bald-output-dyn-relocs`), for x86-64. -/
open Aeneas Aeneas.Std Result ControlFlow bald_output_dyn_relocs
open LoaderIplt (Image Layout Dynamic at_section)
open RelaTable (word word_same Stored stored)
namespace LoaderPacked
variable {σ : Type} [Foreign σ] [Calls σ]
set_option linter.unusedSimpArgs false

/-- The words from `p` on are `ws`, and no other byte differs. -/
structure Holds (old new : List Std.U8) (p : Nat) (ws : List Nat) : Prop where
  long : new.length = old.length
  rest : ∀ j, j < p ∨ p+8*ws.length ≤ j → new[j]? = old[j]?
  word : ∀ k n, ws[k]? = some n → word new (p+8*k) = n

abbrev reader := write_relr.closure.Insts.CoreOpsFunctionFnTupleUsizeU64

/-- What slot `i` gets: its word, or 1 behind the last one, which stands for no address. -/
def slot (ws : List Std.U64) (i : Nat) : Nat := (ws[i]?).elim 1 (·.val)

/-- One round writes slot `i`. -/
theorem round {t : RelrSlots} {ws : Slice Std.U64} (eight : t.size.val = 8) (count : t.count.val = ws.val.length) (out : Image) (i : Std.Usize) (lt : i.val < t.slots.val)
    (room : t.offset.val+8*t.slots.val ≤ out.bytes.ptr.val.length) :
    ∃ mid j b, RelrSlots.write_loop.body reader t.offset t.size t.count t.slots ws t.slots out i = ok (.cont (mid,j)) ∧ j.val = i.val+1 ∧
      mid.bytes.len = out.bytes.len ∧ Stored out.bytes.ptr.val mid.bytes.ptr.val (t.offset.val+8*i.val) b ∧ b.length = 8 ∧ word b 0 = slot ws.val i.val := by
  have top : out.bytes.ptr.val.length ≤ Std.Usize.max := out.bytes.ptr.property
  obtain ⟨j,r1,w1,vj⟩ := Straight.plusSize i 1#usize (by change i.val+1 ≤ _; omega)
  obtain ⟨m,r2,w2,vm⟩ := Straight.timesSize i t.size (by rw [eight]; omega)
  obtain ⟨start,r3,w3,vs⟩ := Straight.plusSize t.offset m (by rw [vm,eight]; omega)
  rw [vm,eight] at vs
  obtain ⟨v,get,vv⟩ : ∃ v : Std.U64, (if i < t.count then core.ops.function.FnOnceShared.call_once reader ws i else ok 1#u64) = ok v ∧ v.val = slot ws.val i.val := by
    by_cases h : i.val < ws.val.length
    · refine ⟨ws.val[i.val],?_,by simp [slot,h]⟩
      rw [ite_eq_left (show i < t.count by scalar_tac)]
      simp [core.ops.function.FnOnceShared.call_once,write_relr.closure.Insts.CoreOpsFunctionFnTupleUsizeU64.call,Slice.index_usize,h]
    · refine ⟨1#u64,?_,by simp [slot,h]⟩
      rw [ite_eq_right (show ¬ i < t.count by scalar_tac)]
  have bytes_ : (core.num.U64.to_le_bytes v).val.length = 8 := by simp
  obtain ⟨b,cut,is⟩ : ∃ b, core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) (core.num.U64.to_le_bytes v) { «end» := t.size } = ok b ∧
      b.val = (core.num.U64.to_le_bytes v).val := by
    refine Straight.result ?_
    step
    simp_all [List.take_of_length_le]
  have long : b.val.length = 8 := by rw [is]; exact bytes_
  obtain ⟨n,old,back,new,sum,sum',cut',copy,put,made⟩ := LeFields.store out.bytes.ptr b start t.size (by rw [long,eight]) (by rw [vs,eight]; omega)
  have cut' : core.slice.index.SliceIndexRangeUsizeSlice.index_mut {start := start, «end» := n} out.bytes.ptr = ok (old,back) := cut'
  refine ⟨⟨{ out.bytes with ptr := new }⟩,j,b.val,?_,vj,rfl,?_,long,?_⟩
  · simp only [RelrSlots.write_loop.body,ite_eq_left (show i < t.slots by scalar_tac),r1,w1,bind_ok,RelrSlots.range,r2,w2,r3,w3,sum,sum',lift,uncurry,
      bald_parallel_write.image.ImageMut.Insts.CoreOpsIndexIndexMutRangeUsizeSliceU8.index_mut,cut',RelrSlots.emit,get,cut,copy,put]
  · rw [← vs.trans (by omega : t.offset.val+i.val*8 = t.offset.val+8*i.val)]
    exact stored made (by rw [vs,long]; omega)
  · rw [word,Stub.field,List.drop_zero,List.take_of_length_le (by omega),is,LeFields.value64,vv]

/-- The loop from slot `i` on. -/
theorem loop_is {t : RelrSlots} {ws : Slice Std.U64} (eight : t.size.val = 8) (count : t.count.val = ws.val.length) :
    ∀ (left : Nat) (i : Std.Usize) (out : Image), i.val+left = t.slots.val → t.offset.val+8*t.slots.val ≤ out.bytes.ptr.val.length →
      ∃ new, RelrSlots.write_loop reader t.offset t.size t.count t.slots out ws t.slots i = ok (new,out.bytes.len) ∧
        Holds out.bytes.ptr.val new.val (t.offset.val+8*i.val) ((List.range' i.val left).map (slot ws.val)) := by
  intro left
  induction left with
  | zero =>
    intro i out all room
    refine ⟨out.bytes.ptr,LoopRounds.last ?_,rfl,fun _ _ => rfl,fun k n no => by simp at no⟩
    simp only [RelrSlots.write_loop.body,ite_eq_right (show ¬ i < t.slots by scalar_tac)]
  | succ left ih =>
    intro i out all room
    obtain ⟨mid,j,b,run,vj,len,one,long,value⟩ := round eight count out i (by omega) room
    obtain ⟨new,rest,done⟩ := ih j mid (by omega) (by rw [one.long]; exact room)
    refine ⟨new,(LoopRounds.more run).trans (by rw [← len]; exact rest),done.long.trans one.long,fun k far => ?_,fun k n at_ => ?_⟩
    · simp only [List.length_map,List.length_range'] at far
      rw [done.rest k (by simp only [List.length_map,List.length_range']; omega),one.rest k (by omega)]
    · cases k with
      | zero =>
        obtain rfl : slot ws.val i.val = n := by simpa using at_
        rw [← value]
        exact word_same fun q lt => by rw [done.rest _ (by omega),Nat.mul_zero,Nat.add_zero,one.own q (by omega),Nat.zero_add]
      | succ k =>
        have := done.word k n (by simpa [List.range'_succ,vj] using at_)
        rwa [vj,show t.offset.val+8*(i.val+1)+8*k = t.offset.val+8*i.val+8*(k+1) by omega] at this

variable {layout : Layout σ} {dynamic : Dynamic σ} {out : Image} {id : bald_layout_merge_types.OutputSectionId} {table : LoaderIplt.Section} {ws : Slice Std.U64}

omit [Calls σ] in
/-- **The section has the words of the packed table, and 1 behind them up to its end.** No other byte of the file changes. -/
theorem packed (x64 : layout.arch = .X86_64) (section_ : dynamic.relr_dyn_sec = some id) (at_ : layout.outsecs.val[id.val]? = some table) (bits : table.sh_type ≠ 8#u32)
    (whole : table.size.val % 8 = 0) (fits : ws.val.length ≤ table.size.val/8) (len : out.bytes.len.val = out.bytes.ptr.val.length)
    (room : table.offset.val+table.size.val ≤ out.bytes.ptr.val.length) :
    ∃ out', write_relr out layout dynamic (some ws) = ok (.Ok (),out') ∧
      Holds out.bytes.ptr.val out'.bytes.ptr.val table.offset.val (ws.val.map (·.val) ++ List.replicate (table.size.val/8-ws.val.length) 1) := by
  have top : out.bytes.ptr.val.length ≤ Std.Usize.max := out.bytes.ptr.property
  have kind : bald_layout_merge_types.OutputSection.is_nobits table = ok false := by
    simp only [bald_layout_merge_types.OutputSection.is_nobits,bald_elf_types.SHT_NOBITS,bits,decide_false]
  have stride : bald_elf_types.Arch.word_size layout.arch = ok 8#u64 := by
    rw [x64]; simp [bald_elf_types.Arch.word_size,bald_elf_types.Arch.is_32bit]
  obtain ⟨_,c1,small1,_⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from.step_spec table.offset)
  obtain ⟨p,rfl,vp⟩ := small1 (by omega)
  obtain ⟨_,c2,small2,_⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from.step_spec table.size)
  obtain ⟨s,rfl,vs⟩ := small2 (by omega)
  have eight : (UScalar.cast .Usize 8#u64 : Std.Usize).val = 8 := by
    rw [UScalar.cast_val_eq]; rcases System.Platform.numBits_eq with e | e <;> simp [UScalarTy.numBits,e]
  obtain ⟨n,div,vn⟩ := Straight.result (Std.Usize.div_spec s (y := UScalar.cast .Usize 8#u64) (by rw [eight]; decide))
  have vn : n.val = table.size.val/8 := by rw [vn,vs,eight]
  have multiple : core.num.Usize.is_multiple_of s (UScalar.cast .Usize 8#u64) = ok true := by
    simp only [core.num.Usize.is_multiple_of,UScalar.is_multiple_of,vs,eight,whole]; rfl
  obtain ⟨e,sum,ve⟩ : ∃ e, Std.Usize.checked_add p s = some e ∧ e.val = p.val+s.val := by
    have := core.num.checked_add_UScalar_bv_spec p s
    cases h : Std.Usize.checked_add p s <;> rw [show core.num.checked_add_UScalar p s = _ from h] at this <;> simp_all
    scalar_tac
  have checked : RelrSlots.checked table.offset table.size (UScalar.cast .Usize 8#u64) (Slice.len ws) out.bytes.len = ok (some ⟨p,UScalar.cast .Usize 8#u64,Slice.len ws,n⟩) := by
    simp only [RelrSlots.checked,Usize.Insts.CoreConvertTryFromFileOffsetTryFromIntError.try_from,c1,c2,core.result.Result.ok,core.option.Try.branch,bind_ok,div,multiple,ite_true,
      ite_eq_right (show ¬ Slice.len ws > n by scalar_tac),lift,sum,ite_eq_right (show ¬ e > out.bytes.len by scalar_tac)]
  obtain ⟨new,run,held⟩ := loop_is (t := ⟨p,UScalar.cast .Usize 8#u64,Slice.len ws,n⟩) (ws := ws) eight (by simp) n.val 0#usize { bytes := { out.bytes with borrow := () } } (by simp)
    (by show p.val+8*n.val ≤ out.bytes.ptr.val.length; omega)
  have same : (List.range' 0 n.val).map (slot ws.val) = ws.val.map (·.val) ++ List.replicate (table.size.val/8-ws.val.length) 1 := by
    apply List.ext_getElem?
    intro k
    by_cases h : k < ws.val.length
    · rw [List.getElem?_append_left (by simpa using h)]
      simp [slot,h,show k < n.val by omega]
    · rw [List.getElem?_append_right (by simpa using h)]
      by_cases h' : k < n.val
      · simp [slot,h,h',show k-ws.val.length < table.size.val/8-ws.val.length by omega,List.getElem?_replicate]
      · simp [h',show ¬ k-ws.val.length < table.size.val/8-ws.val.length by omega,List.getElem?_replicate]
  refine ⟨{ bytes := { ptr := new, len := out.bytes.len, borrow := () } },?_,?_⟩
  · simp only [write_relr,section_,at_section at_,kind,bind_ok,Bool.false_eq_true,ite_false,bald_layout_records.relr.SettledTableSharedASliceU64.words,stride,lift,
      bald_parallel_write.image.ImageMut.len,bald_parallel_write.SharedMut.impl.len,checked,RelrSlots.write]
    simp only at run
    simp only [run,bind_ok,uncurry]
  · rw [← same,← vp]
    simpa using held

#print axioms packed
end LoaderPacked
