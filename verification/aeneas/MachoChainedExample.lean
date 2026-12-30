import MachoChainedSegment
import LoopRounds
import RunSteps

/-! A small segment with two pointers, for which the assumptions about `chain_segment` hold: one to the first import, and one to the image itself. -/
open Aeneas Aeneas.Std Result ControlFlow bald_macho_chained
open RunSteps
open MachoLink.Tables.Chain (Format)
open MachoChainedPages (Ready)
open MachoChainedSegment
open SharedTypes.bald_macho_chain_encoding (Fixup SegmentSpan)
namespace MachoChainedExample
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

theorem push_is {α} (v : alloc.vec.Vec α) (x : α) (h : v.val.length ≤ 1000) : ∃ w, alloc.vec.Vec.push v x = ok w ∧ w.val = v.val++[x] := Straight.result (alloc.vec.Vec.push_spec v x (by scalar_tac))
def slot : Fixup := ⟨0#u64,.Bind 0#u32 0#i64,none⟩
def own : Fixup := ⟨8#u64,.Rebase 4#u64,none⟩
def fixups : Slice Fixup := .from [slot,own] (by scalar_tac)
def span : SegmentSpan := ⟨0#u64,16#u64,0#u64⟩
def blank : Slice Std.U8 := .from (List.replicate 16 0#u8) (by simp; scalar_tac)
theorem fixups_val : fixups.val = [slot,own] := by simp [fixups]

theorem inline_ : bald_macho_chain_encoding.inline_bind_addend_fits false none 0#i64 = ok true := by
  simp [bald_macho_chain_encoding.inline_bind_addend_fits,core.ops.range.RangeInclusive.new,core.ops.range.RangeInclusive.contains,core.cmp.impls.PartialOrdI64.le]
/-! The two words of the chain. -/
theorem bind_word (n : Std.U64) (small : n.val ≤ 100) : ∃ w, pages.word false slot (some 0#u32) n false 0#u64 = ok (.Ok w) := by
  have le : n ≤ 4095#u64 := by change n.val ≤ 4095; omega
  have shl (x : Std.U64) (k : Std.I32) (h : 0 ≤ k.val ∧ k.toNat < 64) : x <<< k = ok ⟨x.bv <<< k.toNat⟩ := Straight.shl x k h
  simp only [pages.word,show slot.kind = .Bind 0#u32 0#i64 from rfl,show bald_macho_chained.bald_macho_chain_encoding.inline_bind_addend_fits false slot.auth 0#i64 = ok true from inline_,bind_ok,ite_true,pages.packed,Bool.false_eq_true,ite_false,bald_macho_chained.bald_macho_chain_encoding.Stride.checked,bald_macho_chained.bald_macho_chain_encoding.next_max,
    core.bool.Bool.then_some,le,decide_true,bald_macho_chained.bald_macho_chain_encoding.pack,lift,core.num.I64.cast_unsigned,bald_macho_chained.bald_macho_chain_encoding.ImportRecordId.raw,
    shl _ 24#i32 (by decide),shl _ 51#i32 (by decide),shl _ 63#i32 (by decide)]
  exact ⟨_,rfl⟩
theorem slide_word (n : Std.U64) (small : n.val ≤ 100) : ∃ w, pages.word false own none n false 0#u64 = ok (.Ok w) := by
  have le : n ≤ 4095#u64 := by change n.val ≤ 4095; omega
  have shl (x : Std.U64) (k : Std.I32) (h : 0 ≤ k.val ∧ k.toNat < 64) : x <<< k = ok ⟨x.bv <<< k.toNat⟩ := Straight.shl x k h
  have shr (x : Std.U64) (k : Std.I32) (h : 0 ≤ k.val ∧ k.toNat < 64) : x >>> k = ok ⟨x.bv >>> k.toNat⟩ := Straight.shr x k h
  have fits : bald_macho_chained.bald_macho_chain_encoding.rebase_target_fits 36#u32 4#u64 = ok (.Ok ()) := by
    unfold bald_macho_chained.bald_macho_chain_encoding.rebase_target_fits
    first
      | (obtain ⟨m,sub,_,vm⟩ := Straight.minus64 ⟨(1#u64).bv <<< (56#i32 : Std.I32).toNat⟩ 1#u64 (by decide)
         simp only [shl _ 56#i32 (by decide),bind_ok,sub,lift]
         have m_ : m = 0xffffffffffffff#u64 := UScalar.eq_of_val_eq (by rw [vm]; decide)
         rw [m_,Straight.shrBy _ _ (by decide),bind_ok,ite_eq_right (by decide)])
      | (simp only [lift,bind_ok]
         rw [ite_eq_right (by decide)])
  simp only [pages.word,own,bind_ok,pages.packed,Bool.false_eq_true,ite_false,bald_macho_chained.bald_macho_chain_encoding.Stride.checked,bald_macho_chained.bald_macho_chain_encoding.next_max,
    core.bool.Bool.then_some,le,decide_true,ite_true,bald_macho_chained.bald_macho_chain_encoding.pack,lift,shr _ 56#i32 (by decide),fits,core.result.Result.Insts.CoreOpsTry.branch,
    shl _ 36#i32 (by decide),shl _ 51#i32 (by decide)]
  exact ⟨_,rfl⟩
theorem store_run (image : Slice Std.U8) (o w : Std.U64) (long : image.val.length = 16) (h : o.val ≤ 8) : ∃ image', pages.store image span o w = ok (.Ok (),image') ∧ image'.val.length = 16 := by
  suffices pages.store image span o w ⦃ r => r.1 = .Ok () ∧ r.2.val.length = 16 ⦄ by
    obtain ⟨⟨r,i⟩,run,e,l⟩ := Straight.result this
    cases e; exact ⟨i,run,l⟩
  unfold pages.store
  simp only [span]
  step*
  · have : at1.val ≤ «at».val := by rw [at1_post,UScalar.cast_val_eq]; exact Nat.mod_le _ _
    scalar_tac
  · have : at1.val ≤ «at».val := by rw [at1_post,UScalar.cast_val_eq]; exact Nat.mod_le _ _
    scalar_tac

theorem page_run (image : Slice Std.U8) (long : image.val.length = 16) (records : Slice (Option Std.U32)) (r : records.val = [some 0#u32,none]) :
    ∃ image', pages.chain_page false image span fixups records 0#usize 16384#u64 false 0#u64 = ok (.Ok 2#usize,image') ∧ image'.val.length = 16 := by
  have i0 : Slice.index_usize fixups 0#usize = ok slot := by simp [Slice.index_usize,fixups_val]
  have i1 : Slice.index_usize fixups 1#usize = ok own := by simp [Slice.index_usize,fixups_val]
  have g1 : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Fixup) fixups 1#usize = ok (some own) := by
    simp [core.slice.Slice.get,core.slice.index.SliceIndexUsizeSlice,core.slice.index.Usize.get,fixups_val]
  have g2 : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Fixup) fixups 2#usize = ok none := by
    simp [core.slice.Slice.get,core.slice.index.SliceIndexUsizeSlice,core.slice.index.Usize.get,fixups_val]
  have r0 : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice (Option Std.U32)) records 0#usize = ok (some (some 0#u32)) := by
    simp [core.slice.Slice.get,core.slice.index.SliceIndexUsizeSlice,core.slice.index.Usize.get,r]
  have r1 : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice (Option Std.U32)) records 1#usize = ok (some none) := by
    simp [core.slice.Slice.get,core.slice.index.SliceIndexUsizeSlice,core.slice.index.Usize.get,r]
  obtain ⟨x,s2,s2',v⟩ := Straight.plusSize 0#usize 1#usize (by scalar_tac)
  obtain rfl : x = 1#usize := UScalar.eq_of_val_eq (by rw [v]; simp)
  obtain ⟨x,s3,s3',v⟩ := Straight.plusSize 1#usize 1#usize (by scalar_tac)
  obtain rfl : x = 2#usize := UScalar.eq_of_val_eq (by rw [v]; simp)
  obtain ⟨x,d0,d0',v⟩ := Straight.minus64 0#u64 0#u64 (by decide)
  obtain rfl : x = 0#u64 := UScalar.eq_of_val_eq (by rw [v]; rfl)
  obtain ⟨x,d1,d1',v⟩ := Straight.minus64 8#u64 0#u64 (by decide)
  obtain rfl : x = 8#u64 := UScalar.eq_of_val_eq (by rw [v]; rfl)
  obtain ⟨x,a0,a0',v⟩ := Straight.plus64 0#u64 8#u64 (by scalar_tac)
  obtain rfl : x = 8#u64 := UScalar.eq_of_val_eq (by rw [v]; rfl)
  obtain ⟨x,a1,a1',v⟩ := Straight.plus64 8#u64 8#u64 (by scalar_tac)
  obtain rfl : x = 16#u64 := UScalar.eq_of_val_eq (by rw [v]; rfl)
  obtain ⟨x,q,v⟩ := UScalar.div_spec 8#u64 (y := 4#u64) (by decide)
  obtain rfl : x = 2#u64 := UScalar.eq_of_val_eq (by rw [v]; rfl)
  have m : core.num.U64.is_multiple_of 8#u64 4#u64 = ok true := by simp [core.num.U64.is_multiple_of,UScalar.is_multiple_of]
  have t0 : pages.strides 0#u64 (some own) 0#u64 16384#u64 false = ok (.Ok 2#u64) := by
    unfold pages.strides
    simp only [show own.offset = 8#u64 from rfl,d0,d0',d1,d1',a0,a0',lift,bind_ok]
    rw [ite_eq_right (by decide),ite_eq_right (by decide)]
    simp only [Bool.false_eq_true,ite_false,bind_ok]
    rw [ite_eq_right (by decide)]
    simp only [m,bind_ok,ite_true,q]
  have t1 : pages.strides 8#u64 none 0#u64 16384#u64 false = ok (.Ok 0#u64) := by
    unfold pages.strides
    simp only [d1,d1',a1,a1',lift,bind_ok]
    rw [ite_eq_right (by decide)]
  obtain ⟨w0,h0⟩ := bind_word 2#u64 (by decide)
  obtain ⟨w1,h1⟩ := slide_word 0#u64 (by decide)
  obtain ⟨m1,k0,l0⟩ := store_run image 0#u64 w0 long (by decide)
  obtain ⟨m2,k1,l1⟩ := store_run m1 8#u64 w1 l0 (by decide)
  refine ⟨m2,?_,l1⟩
  unfold pages.chain_page pages.chain_page_loop
  simp only [i0,bind_ok]
  rw [LoopRounds.more (y := (m1,1#usize)) (by
      simp only [pages.chain_page_loop.body,i0,bind_ok,s2,s2',lift,g1,show slot.offset = 0#u64 from rfl,t0,core.result.Result.Insts.CoreOpsTry.branch,r0,h0,k0,uncurry_apply_pair]
      simp),
    LoopRounds.last (y := (.Ok 2#usize,m2)) (by
      simp only [pages.chain_page_loop.body,i1,bind_ok,s3,s3',lift,g2,show own.offset = 8#u64 from rfl,show slot.offset = 0#u64 from rfl,t1,core.result.Result.Insts.CoreOpsTry.branch,r1,h1,k1,uncurry_apply_pair]
      simp)]

theorem chain_run (image : Slice Std.U8) (long : image.val.length = 16) (records : Slice (Option Std.U32)) (r : records.val = [some 0#u32,none]) :
    ∃ starts image', pages.chain_segment false image span fixups records 16384#u64 false 0#u64 = ok (.Ok starts,image') ∧ starts.val.length = 1 ∧ image'.val.length = 16 := by
  obtain ⟨m,run,lm⟩ := page_run image long records r
  have i0 : Slice.index_usize fixups 0#usize = ok slot := by simp [Slice.index_usize,fixups_val]
  have len : Slice.len fixups = 2#usize := UScalar.eq_of_val_eq (by simp [fixups_val])
  obtain ⟨x,d0,d0',v⟩ := Straight.minus64 0#u64 0#u64 (by decide)
  obtain rfl : x = 0#u64 := UScalar.eq_of_val_eq (by rw [v]; rfl)
  obtain ⟨x,d1,d1',v⟩ := Straight.minus64 16384#u64 0#u64 (by decide)
  obtain rfl : x = 16384#u64 := UScalar.eq_of_val_eq (by rw [v]; rfl)
  obtain ⟨x,q,v⟩ := UScalar.div_spec 0#u64 (y := 16384#u64) (by decide)
  obtain rfl : x = 0#u64 := UScalar.eq_of_val_eq (by rw [v]; rfl)
  obtain ⟨x,q',v⟩ := Straight.result (UScalar.rem_spec 0#u64 (y := 16384#u64) (by decide))
  obtain rfl : x = 0#u64 := UScalar.eq_of_val_eq (by rw [v]; rfl)
  have c : (UScalar.cast .Usize (0#u64 : Std.U64) : Std.Usize) = 0#usize := UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq]; simp)
  obtain ⟨s1,z,vz⟩ := Straight.result (alloc.vec.Vec.resize_spec core.clone.CloneU16 (alloc.vec.Vec.new Std.U16) 0#usize bald_macho_chained.bald_macho_chain_encoding.DYLD_CHAINED_PTR_START_NONE rfl)
  have vz : s1.val = [] := List.eq_nil_of_length_eq_zero (by rw [vz]; simp)
  obtain ⟨s2,p,vp⟩ := push_is s1 (UScalar.cast .U16 (0#u64 : Std.U64)) (by simp [vz])
  refine ⟨s2,m,?_,by simp [vp,vz],lm⟩
  unfold pages.chain_segment pages.chain_segment_loop
  rw [LoopRounds.more (y := (m,s2,2#usize)) (by
      simp only [pages.chain_segment_loop.body,len,i0,show slot.offset = 0#u64 from rfl,show span.offset = 0#u64 from rfl,d0,d0',lift,bind_ok,q,q',c,z,p,d1,d1',run,uncurry_apply_pair,
        core.result.Result.Insts.CoreOpsTry.branch]
      rw [ite_eq_left (by change (0#usize : Std.Usize).val < (2#usize : Std.Usize).val; simp),ite_eq_right (by decide),ite_eq_right (by (show ¬ (UScalar.cast .U64 _ : Std.U64).val ≤ 0); rw [UScalar.cast_val_eq]; simp [bald_macho_chained.bald_macho_chain_encoding.DYLD_CHAINED_PTR_START_MULTI])]),
    LoopRounds.last (y := (.Ok s2,m)) (by simp [pages.chain_segment_loop.body,len])]

def records : Slice (Option Std.U32) := .from [some 0#u32,none] (by scalar_tac)
theorem records_val : records.val = [some 0#u32,none] := by simp [records]

/-- **The chain is one that dyld reads as these two pointers**, in a list with one page. -/
theorem chained : ∃ starts image', pages.chain_segment false blank span fixups records 16384#u64 false 0#u64 = ok (.Ok starts,image') ∧ starts.val.length = 1 ∧
    (∃ words, MachoLink.Tables.Chain.pageStarts ⟨6,false,4,24⟩ 16384 0 (MachoLink.Tables.Chain.paged 16384 1 0 (MachoChainedPages.pointers false false 0#u64 span fixups.val records.val)) =
        .ok (starts.val.map UScalar.val,words) ∧ MachoStore.whole image' = MachoLink.Tables.putAll (MachoStore.whole blank) words) ∧
      starts.val.length ≤ 65535 := by
  obtain ⟨starts,image',run,one,_⟩ := chain_run blank (by simp [blank]) records records_val
  have ready : Ready false span fixups.val records.val := by
    refine ⟨?_,?_,?_,?_⟩ <;> simp [fixups_val,records_val,slot,own,span]
  obtain ⟨words,h,_,stored⟩ := segment (fmt := ⟨6,false,4,24⟩) ready rfl rfl (by decide) (by decide) run
  rw [one] at h
  exact ⟨starts,image',run,one,⟨words,h,stored⟩,(segment_ends ready (by decide) (by decide) run (by intro e; rw [e] at one; cases one)).1⟩
#print axioms chained

end MachoChainedExample
