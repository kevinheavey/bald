import FrameRender

/-! What `Fde::finish` adds to a relocated FDE: its CIE pointer, and its row of the table. -/
open Aeneas Aeneas.Std Result
open LinkReference LinkReference.Frames
namespace FrameFinish

/-- The four bytes at `k` of `out`, as the reader of code addresses sees them. -/
theorem word_at {out : List Std.U8} (s : Slice Std.U8) (is : s.val = out.drop 8) {k v : Nat} (long_ : 8+k+4 ≤ out.length)
    (h : Stub.unsigned ((out.drop (8+k)).take 4) = v) : Relr.Elf.number (LinkBytes.bytes s.val) k 4 = v := by
  rw [LinkFields.number_unsigned _ _ _ (by rw [is,List.length_drop]; omega),is,Stub.field,List.drop_drop]
  exact h

/-- **The decoder reads back the address that the relocation stored**, in the encoding `DW_EH_PE_pcrel | DW_EH_PE_sdata4`. -/
theorem pc_exact {frames origin off : Nat} {r : Live} {out : List Std.U8} (wrote : FrameImage.Wrote frames origin off r out)
    (after : origin ≤ off) (room : frames+off+8 < 18446744073709551616) (short : off+4 < 4294967296)
    (reach : ∃ v, Frames.relative r.span.start (frames+off+8) = .ok v) (low : r.span.start < 18446744073709551616)
    (s : Slice Std.U8) (is : s.val = out.drop 8) (a : Std.U64) (isA : a.val = frames+off+8) :
    ∃ v, bald_eh_frame_pc_begin.decode_pc_begin_in s 0x1b#u8 a 8#usize false = ok (.Ok (v,decide (r.span.size = 0))) ∧
      v.val = r.span.start := by
  obtain ⟨len,holds⟩ := FrameImage.record_holds frames 0 origin off r out wrote after room short reach
  have near : -2147483648 ≤ (r.span.start : Int)-(frames+off+8 : Nat) ∧ (r.span.start : Int)-(frames+off+8 : Nat) < 2147483648 := by
    obtain ⟨v,ok_⟩ := reach
    cases c : (decide (-2147483648 ≤ (r.span.start : Int)-(frames+off+8 : Nat)) &&
        decide ((r.span.start : Int)-(frames+off+8 : Nat) < 2147483648)) with
    | false => simp only [Frames.relative,c] at ok_; cases ok_
    | true => simpa only [Bool.and_eq_true,decide_eq_true_eq] using c
  obtain ⟨v,isV⟩ : ∃ v, v = LinkLayout.Form.signed.bits ((r.span.start : Int)-(frames+off+8 : Nat)) := ⟨_,rfl⟩
  have bits : (v : Int) = ((r.span.start : Int)-(frames+off+8 : Nat))%4294967296 := by
    rw [isV]
    simp only [LinkLayout.Form.bits,LinkLayout.Form.width]
    norm_num
    omega
  have pc := holds ⟨0+off+8,4,v⟩ (by rw [isV]; exact .tail _ (.tail _ (.head _)))
  have size := holds ⟨0+off+12,4,r.span.size⟩ (.tail _ (.tail _ (.tail _ (.head _))))
  have pc' : Relr.Elf.number (LinkBytes.bytes s.val) 0 4 = v := word_at (k := 0) s is (by omega)
    (by simpa only [show 0+off+8-(0+off) = 8+0 by omega] using pc.2.2)
  have size' : Relr.Elf.number (LinkBytes.bytes s.val) 4 4 = r.span.size := word_at (k := 4) s is (by omega)
    (by simpa only [show 0+off+12-(0+off) = 8+4 by omega] using size.2.2)
  refine FramePc.decodes s 0x1b#u8 a r.span.start r.span.size 4 ?_ ?_ rfl (by rw [is,List.length_drop]; omega)
  · have value : SystemLink.Frames.address (LinkBytes.bytes s.val) 0x1b 0 a.val =
        .ok (((if 2147483648 ≤ v then v+18446744073709551616-4294967296 else v)+a.val)%18446744073709551616) := by
      have reads : SystemLink.Machine.x86.read (LinkBytes.bytes s.val) 0 4 = v := pc'
      by_cases c : 2147483648 ≤ v
      · simp only [SystemLink.Frames.address,SystemLink.Frames.pointerSize,reads,c]; rfl
      · simp only [SystemLink.Frames.address,SystemLink.Frames.pointerSize,reads,c]; rfl
    refine value.trans (congrArg Except.ok ?_)
    rw [isA]
    split <;> omega
  · exact congrArg Except.ok size'

#print axioms pc_exact

open bald_output_eh_record
variable {σ : Type} [Foreign σ] [Calls σ]

/-- A sum that fits, as the code adds with overflow checks and without. -/
theorem sum {a b c : Std.U64} (h : c.val = a.val+b.val) : a + b = ok c ∧ Std.U64.wrapping_add a b = c := by
  have low : c.val < 2^64 := c.hBounds
  constructor
  · obtain ⟨z,run,is⟩ := Straight.result (Std.U64.add_spec (x := a) (y := b) (by scalar_tac))
    rw [run,UScalar.eq_of_val_eq (by omega : z.val = c.val)]
  · refine UScalar.eq_of_val_eq ?_
    refine (UScalar.wrapping_add_val_eq (ty := .U64) a b).trans ?_
    rw [← h]
    exact Nat.mod_eq_of_lt (by scalar_tac)

theorem tail_from (out : Slice Std.U8) (h : 8 ≤ out.val.length) : ∃ s, core.slice.index.Slice.index
    (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) out { start := 8#usize } = ok s ∧ s.val = out.val.drop 8 := by
  obtain ⟨s,run,is,_⟩ := Straight.result (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec ⟨8#usize⟩ out h)
  exact ⟨s,run,is⟩

theorem location_exact (linked : FrameRender.Linked σ) (f : Fde (σ := σ)) (out s : Slice Std.U8) (long_ : 8 ≤ out.val.length)
    (is : s.val = out.val.drop 8) (a : Std.U64) (isA : a.val = f.addr.val+8) {v : Std.U64} {b : Bool}
    (run : _root_.bald_eh_frame_pc_begin.decode_pc_begin_in s f.pc_enc a 8#usize false = ok (.Ok (v,b))) :
    Fde.location false f .X86_64 out = ok (.Ok (if b then none else some v)) := by
  obtain ⟨s',cut,is'⟩ := tail_from out long_
  obtain rfl : s' = s := Slice.ext _ _ (is'.trans is.symm)
  have word : (UScalar.cast .Usize 8#u64 : Std.Usize) = 8#usize := UScalar.eq_of_val_eq (by
    simp only [UScalar.cast_val_eq]; cases System.Platform.numBits_eq with | _ h => simp [UScalarTy.numBits,h])
  have next := sum (b := 8#u64) isA
  simp only [Fde.location,bald_elf_types.Arch.word_size,bald_elf_types.Arch.is_32bit,bind_ok,lift,cut,next,linked.decode]
  have both := And.intro next.2 run
  simp only [Bool.false_eq_true,ite_false,bind_ok,word,both]
  cases b <;> rfl

/-- **Finishing an FDE gives it its CIE pointer and one row**, unless its range is empty or no table is asked for. -/
theorem finish_exact (linked : FrameRender.Linked σ) (f : Fde (σ := σ)) (c : FragContext (σ := σ)) (cie : Std.Usize) (collect : Bool)
    (written : WrittenRun (σ := σ)) (out done_ : Slice Std.U8) (arch : c.layout.arch = .X86_64)
    (kept : bald_layout_placement.Deletions.is_empty (σ := σ) c.layout.deletions = ok true) (alone : c.recording = false)
    {g : bald_layout_script_types.Frag} (owner : c.layout.eh.frags.val[cie.val]? = some g) {cieAddr : Std.U64}
    (isCie : cieAddr.val = c.osec.addr.val+c.layout.eh.base.val+g.out_off.val) {back : Std.U32}
    (points : _root_.bald_output_eh_reloc.cie_pointer f.addr cieAddr = ok (some back))
    (link_ : _root_.bald_eh_frame_runs.stores.link false out back = ok done_) {p : Option Std.U64}
    (loc : Fde.location false f .X86_64 done_ = ok (.Ok p)) (room : written.fdes.val.length < Std.Usize.max) :
    ∃ fdes, Fde.finish false false f c cie collect written out = ok (.Ok (),{ written with fdes := fdes },done_) ∧
      fdes.val = written.fdes.val ++ if collect then (p.map fun pc => (pc,f.addr)).toList else [] := by
  have at_ : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice bald_layout_script_types.Frag) c.layout.eh.frags cie = ok g := by
    simp only [alloc.vec.Vec.index,core.slice.index.Usize.index]
    exact FrameRender.index_ owner rfl
  have row : Fde.row false f c.layout collect done_ = ok (.Ok (if collect then p else none),done_) := by
    have same : bald_elf_types.Arch.Insts.CoreCmpPartialEqArch.eq .X86_64 .X86_64 = ok true := by
      simp [bald_elf_types.Arch.Insts.CoreCmpPartialEqArch.eq]
    unfold Fde.row
    rw [arch]
    cases collect <;> cases c.layout.lld <;>
      simp only [loc,same,kept,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,ite_true,ite_false,Bool.false_eq_true]
  have record (w : WrittenRun (σ := σ)) : Fde.record f c w = ok w := by
    simp only [Fde.record,alone,Bool.false_eq_true,ite_false]
  obtain ⟨base,isBase⟩ : ∃ b : Std.U64, b.val = c.osec.addr.val+c.layout.eh.base.val :=
    ⟨⟨BitVec.ofNat 64 (c.osec.addr.val+c.layout.eh.base.val)⟩,Nat.mod_eq_of_lt (by have := cieAddr.hBounds; scalar_tac)⟩
  have lifted (x : Std.U64) : lift x = ok x := rfl
  have first := And.intro (sum isBase) lifted
  have second := sum (a := base) (b := g.out_off) (by rw [isCie,isBase])
  unfold Fde.finish
  simp only [first,bind_ok,linked.arc,at_,second,linked.cie_pointer,points,linked.link,link_,row,core.result.Result.Insts.CoreOpsTry.branch]
  cases collect with
  | false => exact ⟨written.fdes,by simp only [Bool.false_eq_true,ite_false,uncurry_apply_pair,record,bind_ok],by simp⟩
  | true =>
    cases p with
    | none => exact ⟨written.fdes,by simp only [ite_true,uncurry_apply_pair,record,bind_ok],by simp⟩
    | some pc =>
      obtain ⟨w,push,is⟩ := Straight.result (alloc.vec.Vec.push_spec written.fdes (pc,f.addr) room)
      exact ⟨w,by simp only [ite_true,uncurry_apply_pair,push,Bool.false_eq_true,ite_false,record,bind_ok],by simpa using is⟩

#print axioms finish_exact
end FrameFinish
