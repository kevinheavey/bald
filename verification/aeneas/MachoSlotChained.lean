import MachoSlotFixups
import MachoSlotSame
import MachoChainedWhole
import LinkFields

/-! What dyld finds in an image with chained fixups: the rows that Bald planned. See clanker-docs/macho-link-claim.md. -/
open Aeneas Aeneas.Std Result ControlFlow bald_macho_finish_dyld
open PartialLoop (bound pushed)
open ParFold (same)
open MachoSlotRows MachoSlotRequests MachoSlotTables MachoSlotFixups
open MachoLink (View Pointer)
open MachoLink.Image (Draft)
open MachoLink.Tables (Holds)
open MachoOctets (octets)
open MachoStore (whole)
open MachoChainedSpread (Within Separate)
open SharedTypes.bald_macho_opcodes (Rebase Bind)
open SharedTypes.bald_macho_chain_encoding (Fixup Import SegmentSpan)
namespace MachoSlotChained
variable {σ : Type} [Foreign σ] [Calls σ]
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! ## The segments -/

/-- How layout puts the segments for data, in memory and in the file, of which the output has what follows `start`. -/
structure Arranged (layout : bald_macho_layout.ImageLayout) (s : SlotSegments) (start size : Nat) : Prop where
  low : s.text.val ≤ 1
  few : s.data.val.length ≤ 2^12
  ends : ∀ d ∈ s.data.val, d.vmaddr.val+d.vmsize.val < 2^64
  after : ∀ d ∈ s.data.val, s.base.val+layout.text_vmsize.val ≤ d.vmaddr.val
  /-- Segments follow each other. Those with bytes in the file do so there as well. -/
  apart : ∀ (i j : Nat) d e, i < j → s.data.val[i]? = some d → s.data.val[j]? = some e → d.vmaddr.val+d.vmsize.val ≤ e.vmaddr.val ∧
    (d.filesize.val = 0 ∨ e.filesize.val = 0 ∨ d.fileoff.val+d.filesize.val ≤ e.fileoff.val)
  room : start+size < 2^64 ∧ size ≤ Std.Usize.max
  stored : ∀ d ∈ s.data.val, d.filesize.val ≠ 0 → start ≤ d.fileoff.val ∧ d.fileoff.val+d.filesize.val ≤ start+size

theorem Arranged.rising {layout s start size} (h : Arranged layout s start size) : Rising s where
  ends := h.ends
  start := fun d m => by have := h.after d m; omega

/-- A segment for data, as the chains have it. -/
structure Spans (s : SlotSegments) (start : Nat) (d : bald_macho_core.SegOut) (x : SegmentSpan) : Prop where
  offset : x.offset.val+s.base.val = d.vmaddr.val
  size : x.size = d.vmsize
  place : x.file_offset.val = d.fileoff.val-start

/-- All segments: those before the data, the data, and those after it, which have no pointers. -/
structure Spanned (layout : bald_macho_layout.ImageLayout) (s : SlotSegments) (start : Nat) (before data after : List SegmentSpan) : Prop where
  before : before.length = s.text.val+1 ∧ ∀ x ∈ before, x.offset.val+x.size.val ≤ layout.text_vmsize.val
  data : List.Forall₂ (Spans s start) s.data.val data
  after : after.length = 1 ∧ ∀ x ∈ after, x.size.val = 0

variable {layout : bald_macho_layout.ImageLayout} {text : bald_macho_ids.OutputSegmentId} {base : Std.U64}

private theorem snoc {α β : Type} {R : α → β → Prop} : ∀ {xs : List α} {ys : List β} {x : α} {y : β}, List.Forall₂ R xs ys → R x y → List.Forall₂ R (xs++[x]) (ys++[y])
  | _, _, _, _, .nil, h => .cons h .nil
  | _, _, _, _, .cons a t, h => .cons a (snoc t h)

theorem long (n : Std.Usize) : (UScalar.cast .U64 n : Std.U64).val = n.val := by
  rw [UScalar.cast_val_eq]
  have : n.val < 2^System.Platform.numBits := n.bv.isLt
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) (by rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits,h])))

theorem minus_low (a b : Std.U64) : (core.num.U64.saturating_sub a b).val = a.val-b.val :=
  (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le ..) a.bv.isLt))

theorem moved_is {start : Std.Usize} {x : Std.U64} {y} (h : chained_spans.closure.Insts.CoreOpsFunctionFnTupleU64FileOffset.call start x = ok y) : y.val = x.val-start.val := by
  unfold chained_spans.closure.Insts.CoreOpsFunctionFnTupleU64FileOffset.call at h
  simp only [lift,bind_ok] at h
  rw [← same h,minus_low,long]

theorem chained_spans_is {start : Std.Usize} {spans : alloc.vec.Vec SegmentSpan} {size : Nat} (laid : Arranged layout (segments layout text base) start.val size)
    (run : chained_spans layout text base start = ok spans) :
    ∃ l m r, spans.val = l++m++r ∧ Spanned layout (segments layout text base) start.val l m r := by
  have e2 (d) (m : d ∈ (segments layout text base).data.val) : base.val ≤ d.vmaddr.val := laid.rising.start d m
  have low : text.val ≤ 1 := laid.low
  unfold chained_spans at run
  try obtain ⟨_,_,run⟩ := bound run
  try simp only [lift,bind_ok] at run
  obtain ⟨n,index,run⟩ := bound run
  have index : n.val = text.val := by
    obtain ⟨i,ri,vi⟩ := index_is text
    rw [← same (ri.symm.trans index),vi]
  obtain ⟨s1,first,run⟩ := bound run
  have first : s1.val = List.replicate text.val ⟨0#u64,0#u64,0#u64⟩ := by
    split at first
    · rename_i ne
      have is := pushed _ first
      have : text.val = 1 := by
        have : n.val ≠ 0 := fun h => by simp [UScalar.eq_of_val_eq (h.trans (show 0 = (0#usize : Std.Usize).val from rfl))] at ne
        omega
      rw [is,this]; simp [alloc.vec.Vec.with_capacity,alloc.vec.Vec.new]
    · rename_i ne
      have : text.val = 0 := by
        have : n.val = 0 := by simpa using ne
        omega
      rw [← same first,this]; simp [alloc.vec.Vec.with_capacity,alloc.vec.Vec.new]
  obtain ⟨s2,push,run⟩ := bound run
  have second := pushed _ push
  rw [first] at second
  obtain ⟨i,at_,run⟩ := bound run
  obtain rfl : ⟨alloc.vec.Vec.deref layout.data_segs,0⟩ = i := same at_
  obtain ⟨⟨s3,e⟩,loops,run⟩ := bound run
  have third : ∃ m, s3.val = s2.val++m ∧ List.Forall₂ (Spans (segments layout text base) start.val) layout.data_segs.val m := by
    unfold chained_spans_loop at loops
    refine PartialPicks.sweeps (it := core.iter.traits.iterator.IteratorSliceIter _) (xs := layout.data_segs.val)
      (pack := fun i (s : alloc.vec.Vec SegmentSpan × Std.U64) => (i,s.1,s.2))
      (fun rest s => ∃ pre m, layout.data_segs.val = pre++rest ∧ s.1.val = s2.val++m ∧ List.Forall₂ (Spans (segments layout text base) start.val) pre m)
      (fun s => ∃ m, s.1.val = s2.val++m ∧ List.Forall₂ (Spans (segments layout text base) start.val) layout.data_segs.val m)
      ?_ ?_ (each_yields layout.data_segs) (s := (s2,layout.data_fileoff)) ⟨[],[],rfl,by simp,.nil⟩ loops
    · rintro i j d rest ⟨s,e⟩ r next ⟨pre,m,parts,is,each⟩ h
      have h : chained_spans_loop.body base start i s e = ok r := h
      have mem : d ∈ layout.data_segs.val := by rw [parts]; simp
      obtain ⟨o,checked,wraps,vo⟩ := Straight.minus64 d.vmaddr base (e2 d (by simp only [segments,deref_is]; exact mem))
      have e2 := e2 d (by simp only [segments,deref_is]; exact mem)
      unfold chained_spans_loop.body at h
      rw [show core.slice.iter.IteratorSliceIter.next i = _ from next] at h
      simp only [bind_ok,uncurry_apply_pair,checked,wraps,lift] at h
      obtain ⟨p,place,h⟩ := bound h
      obtain ⟨s',push,h⟩ := bound h
      try obtain ⟨_,_,h⟩ := bound h
      cases same h
      exact .inl ⟨(s',_),rfl,pre++[d],m++[⟨o,d.vmsize,p⟩],by rw [parts]; simp,by rw [pushed _ push,is]; simp,
        snoc each ⟨by simp only [segments]; omega,rfl,moved_is place⟩⟩
    · rintro i j ⟨s,e⟩ r next ⟨pre,m,parts,is,each⟩ h
      have h : chained_spans_loop.body base start i s e = ok r := h
      unfold chained_spans_loop.body at h
      rw [show core.slice.iter.IteratorSliceIter.next i = _ from next] at h
      simp only [bind_ok,uncurry_apply_pair] at h
      exact ⟨_,(same h).symm,m,is,by rw [parts]; simpa using each⟩
  obtain ⟨m,is,each⟩ := third
  simp only [uncurry_apply_pair] at run
  -- Only with overflow checks do the sums come first.
  obtain ⟨p,run⟩ : ∃ p, alloc.vec.Vec.push s3 p = ok spans ∧ p.size.val = 0 := by
    first
      | (obtain ⟨_,_,run⟩ := bound run; obtain ⟨_,_,run⟩ := bound run; obtain ⟨_,_,run⟩ := bound run; exact ⟨_,run,rfl⟩)
      | (obtain ⟨_,_,run⟩ := bound run; exact ⟨_,run,rfl⟩)
  have last := pushed _ run.1
  refine ⟨s2.val,m,_,by rw [last,is],⟨by rw [second]; simp [segments],?_⟩,by simpa only [segments,deref_is] using each,rfl,?_⟩
  · intro x mx
    rw [second,List.mem_append] at mx
    rcases mx with mx | mx
    · rw [(List.mem_replicate.mp mx).2]; exact Nat.zero_le _
    · rw [List.mem_singleton.mp mx]; exact Nat.le_of_eq (Nat.zero_add _)
  · intro x mx; rw [List.mem_singleton.mp mx]; exact run.2
#print axioms chained_spans_is

/-! ## One fixup after the other -/

theorem fixup_same {f g : Fixup} (h : bald_macho_chain_encoding.Fixup.Insts.CoreCloneClone.clone f = ok g) : g = f := by
  obtain ⟨o,k,a⟩ := f
  cases k <;> cases a <;>
    simp [bald_macho_chain_encoding.Fixup.Insts.CoreCloneClone.clone,bald_macho_chain_encoding.FixupKind.Insts.CoreCloneClone.clone,core.option.CloneOption.clone,lift,
      bald_macho_chain_encoding.ImportId.Insts.CoreCloneClone.clone,bald_macho_chain_encoding.Auth.Insts.CoreCloneClone.clone,core.clone.impls.CloneU64.clone,core.clone.impls.CloneI64.clone] at h <;> exact h.symm

/-- What the output has in the places of pointers, before the chains are written. -/
def Told (s : SlotSegments) (now : Nat → Int) (output : Slice Std.U8) (start : Nat) : Prop :=
  ∀ d ∈ s.data.val, ∀ off, off+8 ≤ d.vmsize.val → off+8 ≤ d.filesize.val →
    CoreLink.field (whole output) (d.fileoff.val+off-start) 8 = .ok (now (d.vmaddr.val+off)%2^64).toNat

/-- Bytes of a row's field are in the file. -/
def Kept (s : SlotSegments) (seg off : Nat) : Prop := ∀ d, s.data.val[seg-(s.text.val+1)]? = some d → off+8 ≤ d.filesize.val

theorem wraps_back {n a b : Nat} (lt : b < n) (le : b ≤ a) (small : a-b < n) : (a%n+(n-b))%n = a-b := by
  rw [Nat.mod_add_mod,show a+(n-b) = a-b+n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt small]

theorem field_place {start : Std.Usize} {size : Nat} (laid : Arranged layout (segments layout text base) start.val size) {r : Rebase}
    (whole_ : Whole (segments layout text base) r.seg.val r.seg_off.val) (kept : Kept (segments layout text base) r.seg.val r.seg_off.val) {p : Std.Usize}
    (run : rebase_field layout text r start = ok p) :
    ∃ d ∈ (segments layout text base).data.val, r.seg_off.val+8 ≤ d.vmsize.val ∧ r.seg_off.val+8 ≤ d.filesize.val ∧ p.val = d.fileoff.val+r.seg_off.val-start.val ∧ p.val+8 ≤ size ∧
      placeOf (segments layout text base) r.seg r.seg_off = d.vmaddr.val+r.seg_off.val := by
  obtain ⟨d,past,at_,inside,place⟩ := whole_place whole_
  have mem := List.mem_of_getElem? at_
  have here := kept d at_
  obtain ⟨after,within⟩ := laid.stored d mem (by omega)
  obtain ⟨room,small⟩ := laid.room
  have max : Std.U64.max = 2^64-1 := by simp [Std.U64.max,Std.U64.numBits]
  obtain ⟨z,checked,wraps,vz⟩ := Straight.plus64 d.fileoff r.seg_off (by omega)
  have p_ : p.val = d.fileoff.val+r.seg_off.val-start.val := by
    unfold rebase_field at run
    rw [show segment_address layout text r.seg = _ from address_is past at_] at run
    simp only [bind_ok,uncurry_apply_pair,checked,wraps,lift] at run
    rw [← same run,core.num.Usize.wrapping_sub_val_eq,UScalar.cast_val_eq,UScalar.size_def]
    have lt : start.val < 2^UScalarTy.Usize.numBits := start.bv.isLt
    have top : Std.Usize.max = 2^UScalarTy.Usize.numBits-1 := by simp [Std.Usize.max,Std.Usize.numBits]
    have := wraps_back (n := 2^UScalarTy.Usize.numBits) (a := z.val) (b := start.val) lt (by omega) (by omega)
    rw [this,vz]
  exact ⟨d,mem,inside,here,p_,by omega,place⟩

theorem slid {start : Std.Usize} {output : Slice Std.U8} {binds : alloc.vec.Vec Fixup} {rs : alloc.vec.Vec Rebase} {now : Nat → Int}
    (laid : Arranged layout (segments layout text base) start.val output.val.length) (told : Told (segments layout text base) now output start.val) {r : Rebase} {k : Nat}
    (there : rs.val[k]? = some r) (whole_ : Whole (segments layout text base) r.seg.val r.seg_off.val) (kept : Kept (segments layout text base) r.seg.val r.seg_off.val)
    {o : Std.U64 × Std.U32} (moves : Moves (segments layout text base) (r,binds.val.length+k) o) {f : Fixup}
    (run : build_chained.closure_1.Insts.CoreOpsFunctionFnTupleShared3PairU64U32Fixup.call (binds,rs,layout,text,start,output,base) o = ok f) :
    Slid (segments layout text base) now r f := by
  obtain ⟨off,index⟩ := o
  obtain ⟨here,number⟩ := moves
  simp only at here number
  have wide : (UScalar.cast .Usize index : Std.Usize).val = index.val := by
    rw [UScalar.cast_val_eq]
    have : index.val < 2^32 := index.bv.isLt
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) (by rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits,h])))
  unfold build_chained.closure_1.Insts.CoreOpsFunctionFnTupleShared3PairU64U32Fixup.call at run
  simp only [lift,bind_ok] at run
  have none_ : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Fixup) (alloc.vec.Vec.deref binds) (UScalar.cast .Usize index) = ok none := by
    simp only [core.slice.Slice.get,core.slice.index.SliceIndexUsizeSlice,core.slice.index.Usize.get]
    simp [Slice.getElem?_Usize_eq,deref_is,wide,number]
  simp only [uncurry_apply_pair] at run
  rw [none_,bind_ok] at run
  obtain ⟨n,checked,wraps,vn⟩ := Straight.minusSize (UScalar.cast .Usize index) (alloc.vec.Vec.len binds) (by rw [wide,number]; simp)
  simp only [checked,wraps,bind_ok] at run
  obtain ⟨r',got,run⟩ := bound run
  have : r' = r := by
    have := PartialLoop.got r' got
    rw [show n.val = k by rw [vn,wide,number]; simp,there] at this
    exact (Option.some.inj this).symm
  subst this
  obtain ⟨p,place,run⟩ := bound run
  obtain ⟨d,mem,inside,filed,at_,room,is⟩ := field_place laid whole_ kept place
  obtain ⟨q,checked,wraps,vq⟩ := Straight.plusSize p 8#usize (by have := laid.room.2; have : (8#usize : Std.Usize).val = 8 := rfl; omega)
  simp only [checked,wraps,bind_ok] at run
  obtain ⟨part,cut,run⟩ := bound run
  obtain ⟨part',cut',vals⟩ := Stub.middle output p q (by omega) (by rw [vq]; exact room)
  cases same (cut.symm.trans cut')
  obtain ⟨a,copied,va⟩ := Stub.array (n := 8#usize) part (by rw [vals,vq]; simp; have : (8#usize : Std.Usize).val = 8 := rfl; omega)
  rw [copied,bind_ok] at run
  simp only [core.result.Result.expect,bind_ok] at run
  have value : (core.num.U64.from_le_bytes a).val = (now (placeOf (segments layout text base) r'.seg r'.seg_off)%2^64).toNat := by
    have e := told d mem r'.seg_off.val inside filed
    rw [← at_,← is] at e
    have f := LinkFields.field_unsigned output.val p.val 8 room
    have : whole output = LinkBytes.bytes output.val := ByteArray.ext (by simp only [whole,MachoLink.Tables.file,LinkBytes.bytes,List.data_toByteArray]; rfl)
    rw [this,f] at e
    rw [Stub.word64,va,vals,vq]
    refine Eq.trans ?_ (Except.ok.inj e)
    unfold Stub.field
    rw [show p.val+(8#usize : Std.Usize).val-p.val = 8 from Nat.add_sub_cancel_left ..]
  cases same run
  refine ⟨here,rfl,_,rfl,?_⟩
  rw [core.num.U64.wrapping_sub_val_eq,UScalar.size_def,value]
  have lt : base.val < 2^64 := base.bv.isLt
  have small : (now (placeOf (segments layout text base) r'.seg r'.seg_off)%2^64).toNat < 2^64 := by omega
  change (_%2^64+base.val)%2^64 = _
  change ((_+(2^64-base.val))%2^64+base.val)%2^64 = _
  omega
#print axioms slid

/-- A fixup of a bind is the planned one. -/
theorem kept_bind {start : Std.Usize} {output : Slice Std.U8} {binds : alloc.vec.Vec Fixup} {rs : alloc.vec.Vec Rebase} {o : Std.U64 × Std.U32} {f g : Fixup}
    (there : binds.val[o.2.val]? = some f)
    (run : build_chained.closure_1.Insts.CoreOpsFunctionFnTupleShared3PairU64U32Fixup.call (binds,rs,layout,text,start,output,base) o = ok g) : g = f := by
  obtain ⟨off,index⟩ := o
  have wide : (UScalar.cast .Usize index : Std.Usize).val = index.val := by
    rw [UScalar.cast_val_eq]
    have : index.val < 2^32 := index.bv.isLt
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) (by rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits,h])))
  unfold build_chained.closure_1.Insts.CoreOpsFunctionFnTupleShared3PairU64U32Fixup.call at run
  simp only [lift,bind_ok] at run
  have some_ : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Fixup) (alloc.vec.Vec.deref binds) (UScalar.cast .Usize index) = ok (some f) := by
    simp only [core.slice.Slice.get,core.slice.index.SliceIndexUsizeSlice,core.slice.index.Usize.get]
    simp only at there
    simp [Slice.getElem?_Usize_eq,deref_is,wide,there]
  simp only [uncurry_apply_pair] at run
  rw [some_,bind_ok] at run
  exact fixup_same run
#print axioms kept_bind

/-! ## The encoder -/

theorem sorted_is {s out : Slice Fixup} (run : alloc.slice.Slice.sort_by_key
      bald_macho_finish_dyld.bald_macho_chained.build_for_target.closure.Insts.CoreOpsFunctionFnMutTupleShared4FixupU64 core.cmp.OrdU64 s () = ok out) :
    out.val.Perm s.val ∧ out.val.Pairwise fun f g => f.offset.val ≤ g.offset.val := by
  have law : bald_par.sort.Order (fun a b : Fixup => do
      let (x,_) ← bald_macho_finish_dyld.bald_macho_chained.build_for_target.closure.Insts.CoreOpsFunctionFnMutTupleShared4FixupU64.call_mut () a
      let (y,_) ← bald_macho_finish_dyld.bald_macho_chained.build_for_target.closure.Insts.CoreOpsFunctionFnMutTupleShared4FixupU64.call_mut () b
      core.cmp.OrdU64.cmp x y) s.val (fun a b => decide (a.offset.val < b.offset.val)) := by
    refine ⟨?_,?_,?_⟩
    · intro a _ b _
      refine ⟨compare a.offset.val b.offset.val,?_,by simp [compare_lt_iff_lt]⟩
      simp only [bald_macho_finish_dyld.bald_macho_chained.build_for_target.closure.Insts.CoreOpsFunctionFnMutTupleShared4FixupU64,
        bald_macho_finish_dyld.bald_macho_chained.build_for_target.closure.Insts.CoreOpsFunctionFnMutTupleShared4FixupU64.call_mut,bind_ok,uncurry_apply_pair]
    · intro a _ b _ lt
      simp at lt ⊢; omega
    · intro a _ b _ c _ ab bc
      simp at ab bc ⊢; omega
  obtain ⟨o,run',is⟩ := ParLaws.stable_ok law
  have : o = out := same (run'.symm.trans run)
  subst this
  refine ⟨is ▸ List.mergeSort_perm ..,?_⟩
  rw [is]
  exact (ParLaws.mergeSort_ordered law.2.1 law.2.2).imp fun h => by simpa using h

theorem build_for_target_is {image image' : Slice Std.U8} {segs : Slice SegmentSpan} {fixups fixups' : Slice Fixup} {imports : Slice Import} {page : Std.U64} {arm : Bool}
    {base : Option Std.U64} {out : alloc.vec.Vec Std.U8}
    (run : bald_macho_finish_dyld.bald_macho_chained.build_for_target image segs fixups imports page arm base = ok (.Ok out,image',fixups')) :
    ∃ (sorted : Slice Fixup) (page' : Std.U16) (absolute : Bool) (b : Std.U64), sorted.val.Perm fixups.val ∧ (sorted.val.Pairwise fun f g => f.offset.val ≤ g.offset.val) ∧ page'.val = page.val ∧
      (absolute = true → base = some b) ∧ _root_.bald_macho_chained.describe image segs sorted imports page' arm absolute b = ok (.Ok (some out),image') := by
  unfold bald_macho_finish_dyld.bald_macho_chained.build_for_target at run
  obtain ⟨t,small,run⟩ := bound run
  cases t with
  | Err e =>
    simp only at run
    obtain ⟨_,_,run⟩ := bound run
    cases same run
  | Ok page' =>
    simp only at run
    split at run
    · obtain ⟨_,_,run⟩ := bound run; cases same run
    have size : page'.val = page.val := by
      unfold bald_macho_finish_dyld.U16.Insts.CoreConvertTryFromU64TryFromIntError.try_from at small
      have small := same small
      split at small
      · cases small; simp
      · cases small
    obtain ⟨sorted,sorts,run⟩ := bound run
    obtain ⟨perm,up⟩ := sorted_is sorts
    obtain ⟨⟨absolute,b⟩,at_,run⟩ := bound run
    simp only [uncurry_apply_pair] at run
    obtain ⟨⟨r,image2⟩,described,run⟩ := bound run
    simp only [uncurry_apply_pair] at run
    rw [MachoSlotSame.describe_same] at described
    refine ⟨sorted,page',absolute,b,perm,up,size,fun yes => ?_,?_⟩
    · cases base with
      | none => cases same at_; cases yes
      | some c => cases same at_; rfl
    · cases r with
      | Err e => simp only at run; obtain ⟨_,_,run⟩ := bound run; cases same run
      | Ok t =>
        cases t with
        | none => simp only at run; obtain ⟨_,_,run⟩ := bound run; cases same run
        | some t => cases same run; exact described
#print axioms build_for_target_is

/-- **What Bald gives the encoder**: a fixup for each place in the plan, in some order. -/
theorem build_chained_is {par : bald_par.Par} {output output' : Slice Std.U8} {start : Std.Usize} {input : ChainedInput} {out : alloc.vec.Vec Std.U8}
    (run : build_chained par output start input = ok (.Ok out,output')) :
    ∃ (fixups : List Fixup) (spans : alloc.vec.Vec SegmentSpan) (sorted : Slice Fixup) (page : Std.U16) (absolute : Bool) (b : Std.U64),
      List.Forall₂ (fun o f => build_chained.closure_1.Insts.CoreOpsFunctionFnTupleShared3PairU64U32Fixup.call
        (input.planned.binds,input.planned.rebases,input.layout,input.text_segment,start,output,input.base) o = ok f) input.planned.order.val fixups ∧
      chained_spans input.layout input.text_segment input.base start = ok spans ∧ sorted.val.Perm fixups ∧ (sorted.val.Pairwise fun f g => f.offset.val ≤ g.offset.val) ∧
      page.val = input.page.val ∧ (absolute = true → b = input.base) ∧
      _root_.bald_macho_chained.describe output (alloc.vec.Vec.deref spans) sorted (alloc.vec.Vec.deref input.planned.imports) page input.layout.arm64e absolute b =
        ok (.Ok (some out),output') := by
  unfold build_chained at run
  obtain ⟨i,at_,run⟩ := bound run
  obtain rfl : ⟨alloc.vec.Vec.deref input.planned.rebases,0⟩ = i := same at_
  unfold build_chained_loop at run
  refine PartialPicks.sweeps (S := Unit) (it := core.iter.traits.iterator.IteratorSliceIter _) (xs := input.planned.rebases.val) (pack := fun i _ => i) (fun _ _ => True)
    (fun r => ∀ out output', r = (.Ok out,output') → ∃ (fixups : List Fixup) (spans : alloc.vec.Vec SegmentSpan) (sorted : Slice Fixup) (page : Std.U16) (absolute : Bool) (b : Std.U64),
      List.Forall₂ (fun o f => build_chained.closure_1.Insts.CoreOpsFunctionFnTupleShared3PairU64U32Fixup.call
        (input.planned.binds,input.planned.rebases,input.layout,input.text_segment,start,output,input.base) o = ok f) input.planned.order.val fixups ∧
      chained_spans input.layout input.text_segment input.base start = ok spans ∧ sorted.val.Perm fixups ∧ (sorted.val.Pairwise fun f g => f.offset.val ≤ g.offset.val) ∧
      page.val = input.page.val ∧ (absolute = true → b = input.base) ∧
      _root_.bald_macho_chained.describe output (alloc.vec.Vec.deref spans) sorted (alloc.vec.Vec.deref input.planned.imports) page input.layout.arm64e absolute b =
        ok (.Ok (some out),output'))
    ?_ ?_ (each_yields input.planned.rebases) (s := ()) trivial run out output' rfl
  · intro i j r rest _ q next _ h
    unfold build_chained_loop.body at h
    rw [show core.slice.iter.IteratorSliceIter.next i = _ from next] at h
    simp only [bind_ok,uncurry_apply_pair] at h
    obtain ⟨p,_,h⟩ := bound h
    obtain ⟨_,_,h⟩ := bound h
    obtain ⟨b,_,h⟩ := bound h
    split at h
    · obtain ⟨_,_,h⟩ := bound h
      obtain ⟨_,_,h⟩ := bound h
      cases same h
      exact .inr ⟨_,rfl,nofun⟩
    · cases same h; exact .inl ⟨(),rfl,trivial⟩
  · intro i j _ q next _ h
    unfold build_chained_loop.body at h
    rw [show core.slice.iter.IteratorSliceIter.next i = _ from next] at h
    simp only [bind_ok,uncurry_apply_pair] at h
    obtain ⟨it,h1,h⟩ := bound h
    obtain ⟨m,h2,h⟩ := bound h
    obtain ⟨fixups,h3,h⟩ := bound h
    obtain ⟨_,_,h⟩ := bound h
    obtain ⟨spans,h4,h⟩ := bound h
    obtain ⟨⟨s,_⟩,h5,h⟩ := bound h
    obtain ⟨o,h6,h⟩ := bound h
    obtain ⟨⟨r,output2,x⟩,h7,h⟩ := bound h
    simp only [uncurry_apply_pair] at h
    obtain ⟨r1,h8,h⟩ := bound h
    cases same h
    refine ⟨_,rfl,?_⟩
    intro out output' is
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj is
    cases r with
    | Err e => unfold core.result.Result.map_err at h8; obtain ⟨_,_,h8⟩ := bound h8; cases same h8
    | Ok t =>
      cases same h8
      obtain ⟨sorted,page,absolute,b,perm,up,size,at_,described⟩ := build_for_target_is h7
      refine ⟨fixups.val,spans,sorted,page,absolute,b,?_,h4,?_,up,size,fun yes => ?_,described⟩
      · cases same h1
        cases same h2
        exact ParFold.each_back (ParLaws.collect_map (ParLaws.gives_iter par input.planned.order.slice) _ _ h3)
      · have : s.val = fixups.val := by
          have := congrArg (·.1.val) (same h5)
          simpa [alloc.vec.Vec.deref_mut,alloc.vec.Vec.val] using this.symm
        rw [← this]; exact perm
      · have at_ := at_ yes
        subst at_
        cases e : input.legacy_chained <;> rw [e] at h6 <;> cases same h6
        rfl
#print axioms build_chained_is

/-! ## The whole image -/

/-- What the rows have to be, so that chains can say it. A name has one library. Only arm64e has signed pointers. -/
structure Rows (s : SlotSegments) (rs : List Rebase) (bs : List Bind) : Prop where
  rebases : ∀ r ∈ rs, Whole s r.seg.val r.seg_off.val ∧ Kept s r.seg.val r.seg_off.val ∧ r.auth = none
  binds : ∀ b ∈ bs, Whole s b.seg.val b.seg_off.val ∧ Kept s b.seg.val b.seg_off.val ∧ b.auth = none
  names : ∀ b ∈ bs, -3 ≤ b.dylib_ordinal.val ∧ 0#u8 ∉ b.name.val
  one : ∀ b ∈ bs, ∀ c ∈ bs, b.name = c.name → b.dylib_ordinal = c.dylib_ordinal ∧ b.weak = c.weak
  few : bs.length+rs.length ≤ Std.Usize.max

/-- The finished file has the table where the header says, and in the segments for data what Bald left there. -/
structure Filled (file : ByteArray) (d : Draft) (v : View) (input : ChainedInput) (s : SlotSegments) (start : Nat) (output : Slice Std.U8) (out : List Std.U8) : Prop where
  read : MachoLink.Image.tables file d = .ok v
  table : ∃ t, d.sources.chains = some t ∧ Holds file t.offset (octets out) ∧ out.length ≤ t.size ∧ t.offset+t.size ≤ file.size
  others : d.sources.rebase = none ∧ d.sources.bind = none ∧ d.sources.weak = none ∧ d.sources.lazy = none
  arch : input.layout.arm64e = decide (d.view.arch = .arm64e)
  page : input.page.val = d.view.arch.page
  base : d.view.base = s.base.val ∧ s.base.val < 2^55
  count : d.view.segments.toList.length = s.text.val+1+s.data.val.length+1
  segments : ∀ (k : Nat) e, s.data.val[k]? = some e → ∃ g, d.view.segments.toList[s.text.val+1+k]? = some g ∧ g.region.address = e.vmaddr.val ∧ g.region.size = e.vmsize.val ∧
    g.region.stored = e.filesize.val ∧ (e.filesize.val ≠ 0 → g.region.offset = e.fileoff.val)
  kept : ∀ e ∈ s.data.val, ∀ off, off+8 ≤ e.filesize.val → ∀ l : List UInt8, l.length = 8 → Holds (whole output) (e.fileoff.val+off-start) l → Holds file (e.fileoff.val+off) l

/-- The segment that a fixup is in. -/
def Home (s : SlotSegments) (f : Fixup) (k : Nat) (e : bald_macho_core.SegOut) (off : Nat) : Prop :=
  s.data.val[k]? = some e ∧ f.offset.val+s.base.val = e.vmaddr.val+off ∧ off+8 ≤ e.vmsize.val ∧ off+8 ≤ e.filesize.val

theorem home_is {s : SlotSegments} {seg : bald_macho_ids.OutputSegmentId} {off : Std.U64} {f : Fixup} (whole_ : Whole s seg.val off.val) (kept : Kept s seg.val off.val)
    (place : f.offset.val+s.base.val = placeOf s seg off) : ∃ k e o, Home s f k e o := by
  obtain ⟨e,_,at_,room,is⟩ := whole_place whole_
  exact ⟨_,e,off.val,at_,place.trans is,room,kept e at_⟩

/-- Only the segment of a fixup has it. -/
theorem within_is {layout : bald_macho_layout.ImageLayout} {s : SlotSegments} {start size : Nat} {l m r : List SegmentSpan} (laid : Arranged layout s start size)
    (spanned : Spanned layout s start l m r) {i : Nat} {x : SegmentSpan} (at_ : (l++m++r)[i]? = some x) {f : Fixup} {k e off} (home : Home s f k e off) (inside : Within x f) :
    i = s.text.val+1+k ∧ Spans s start e x := by
  obtain ⟨there,place,room,_⟩ := home
  obtain ⟨lo,hi⟩ := inside
  have after := laid.after e (List.mem_of_getElem? there)
  have ends := laid.ends e (List.mem_of_getElem? there)
  rw [List.getElem?_append,List.length_append] at at_
  split at at_
  · rename_i less
    rw [List.getElem?_append] at at_
    split at at_
    · have := spanned.before.2 x (List.mem_of_getElem? at_)
      omega
    · rename_i more
      have count := spanned.data.length_eq
      obtain ⟨d,at'⟩ : ∃ d, s.data.val[i-l.length]? = some d := ⟨_,List.getElem?_eq_getElem (by omega)⟩
      have span : Spans s start d x := by
        have := spanned.data.get (i := i-l.length) (by omega) (by omega)
        rw [List.getElem?_eq_some_iff] at at' at_
        obtain ⟨_,rfl⟩ := at'
        obtain ⟨_,rfl⟩ := at_
        simpa using this
      have o := span.offset
      have z := congrArg UScalar.val span.size
      rcases Nat.lt_trichotomy (i-l.length) k with h | h | h
      · have := (laid.apart _ _ d e h at' there).1; omega
      · subst h
        cases Option.some.inj (at'.symm.trans there)
        exact ⟨by have := spanned.before.1; omega,span⟩
      · have := (laid.apart _ _ e d h there at').1; omega
  · have := spanned.after.2 x (List.mem_of_getElem? at_)
    omega
#print axioms within_is

theorem bind_told {s : SlotSegments} {imports : List Import} {bs : List Bind} (rows : ∀ b ∈ bs, ∀ c ∈ bs, b.name = c.name → b.dylib_ordinal = c.dylib_ordinal ∧ b.weak = c.weak)
    (from_ : ∀ m ∈ imports, ∃ b ∈ bs, m = ⟨b.name,b.dylib_ordinal,b.weak⟩) {b : Bind} (mem : b ∈ bs) (plain : b.auth = none) {f : Fixup} (asks : Asks s imports b f) :
    MachoChainedWhole.aimed s.base.val imports f = bindPointer s b := by
  obtain ⟨place,sign,i,m,kind,at_,called⟩ := asks
  obtain ⟨c,mc,rfl⟩ := from_ m (List.mem_of_getElem? at_)
  obtain ⟨lib,weak⟩ := rows c mc b mem called
  simp only at called
  unfold MachoChainedWhole.aimed bindPointer
  rw [kind]
  simp only [at_,sign,plain,MachoChainedWhole.signOf,Option.map_none,called,lib,weak]
  rw [show s.base.val+f.offset.val = placeOf s b.seg b.seg_off by omega]
  rfl

theorem slide_told {s : SlotSegments} {imports : List Import} {now : Nat → Int} {r : Rebase} (plain : r.auth = none) {f : Fixup} (slid : Slid s now r f) :
    MachoChainedWhole.aimed s.base.val imports f = slidePointer s now r := by
  obtain ⟨place,sign,t,kind,value⟩ := slid
  unfold MachoChainedWhole.aimed slidePointer MachoLink.Bald.Requests.slide
  rw [kind]
  simp only [value,sign,plain,MachoChainedWhole.signOf,Option.map_none]
  rw [show s.base.val+f.offset.val = placeOf s r.seg r.seg_off by omega]

private theorem labelled {α : Type} {what : String} {r : CoreLink.Result α} {y : α} (h : CoreLink.label what r = .ok y) : r = .ok y := by
  cases r with
  | ok _ => exact h
  | error _ => cases h

private theorem both {α β : Type} {R : α → β → Prop} : ∀ {a b : List α} {c : List β}, List.Forall₂ R (a++b) c → ∃ x y, List.Forall₂ R a x ∧ List.Forall₂ R b y ∧ c = x++y
  | [], _, c, h => ⟨[],c,.nil,h,rfl⟩
  | _ :: _, _, _, .cons one h => by
    obtain ⟨x,y,h1,h2,rfl⟩ := both h
    exact ⟨_ :: x,y,.cons one h1,h2,rfl⟩

/-- The fixups are those of the binds and of the rebases, each once. -/
theorem fixups_are {start : Std.Usize} {output : Slice Std.U8} {s : SlotSegments} {now : Nat → Int} {bs : List Bind} {rs : alloc.vec.Vec Rebase} {imports : List Import} {binds : alloc.vec.Vec Fixup}
    {order : List (Std.U64 × Std.U32)} {os ms : List (Std.U64 × Std.U32)} {fixups : List Fixup}
    (each : List.Forall₂ (Asks s imports) bs binds.val) (perm : order.Perm (os++ms)) (listed : Listed binds.val os)
    (moves : List.Forall₂ (Moves s) (rs.val.zipIdx bs.length) ms)
    (slides : ∀ k r o f, rs.val[k]? = some r → Moves s (r,binds.val.length+k) o →
      build_chained.closure_1.Insts.CoreOpsFunctionFnTupleShared3PairU64U32Fixup.call (binds,rs,layout,text,start,output,base) o = ok f → Slid s now r f)
    (all : List.Forall₂ (fun o f => build_chained.closure_1.Insts.CoreOpsFunctionFnTupleShared3PairU64U32Fixup.call (binds,rs,layout,text,start,output,base) o = ok f) order fixups) :
    ∃ gs, fixups.Perm (binds.val++gs) ∧ List.Forall₂ (Slid s now) rs.val gs := by
  obtain ⟨made,all',perm'⟩ : ∃ made, List.Forall₂ (fun o f => build_chained.closure_1.Insts.CoreOpsFunctionFnTupleShared3PairU64U32Fixup.call (binds,rs,layout,text,start,output,base) o = ok f)
      (os++ms) made ∧ made.Perm fixups := List.perm_comp_forall₂ perm.symm all
  obtain ⟨xs,gs,h1,h2,rfl⟩ : ∃ xs gs, List.Forall₂ (fun o f => build_chained.closure_1.Insts.CoreOpsFunctionFnTupleShared3PairU64U32Fixup.call (binds,rs,layout,text,start,output,base) o = ok f) os xs ∧
      List.Forall₂ (fun o f => build_chained.closure_1.Insts.CoreOpsFunctionFnTupleShared3PairU64U32Fixup.call (binds,rs,layout,text,start,output,base) o = ok f) ms gs ∧ made = xs++gs := both all'
  have size := each.length_eq
  refine ⟨gs,?_,?_⟩
  · have : xs = binds.val := by
      have count : os.length = binds.val.length := by have := congrArg List.length listed; simpa using this
      refine List.ext_getElem (h1.length_eq.symm.trans count) fun k lt lt' => ?_
      have call := h1.get (i := k) (by omega) lt
      have o := congrArg (·[k]?) listed
      simp only [List.getElem?_map,List.getElem?_zipIdx,List.getElem?_eq_getElem lt',List.getElem?_eq_getElem (show k < os.length by omega),Option.map_some,Option.some.injEq,Prod.mk.injEq,Nat.zero_add] at o
      exact kept_bind (by simp only [List.get_eq_getElem]; rw [o.2]; exact List.getElem?_eq_getElem lt') call
    rw [← this]; exact perm'.symm
  · refine List.forall₂_iff_get.mpr ⟨?_,fun k lt lt' => ?_⟩
    · have := moves.length_eq
      have := h2.length_eq
      simp only [List.length_zipIdx] at *
      omega
    · have count := moves.length_eq
      simp only [List.length_zipIdx] at count
      have call := h2.get (i := k) (by omega) lt'
      have move := moves.get (i := k) (by simpa using lt) (by omega)
      simp only [List.get_eq_getElem,List.getElem_zipIdx] at call move ⊢
      exact slides k _ _ _ (List.getElem?_eq_getElem lt) (by rw [← size]; simpa [Nat.add_comm] using move) call
#print axioms fixups_are

/-- **dyld finds the rows that Bald planned, and no others.** -/
theorem chained_read {par : bald_par.Par} {bs : alloc.vec.Vec Bind} {rs : alloc.vec.Vec Rebase} {output output' : Slice Std.U8} {start : Std.Usize} {input : ChainedInput}
    {out : alloc.vec.Vec Std.U8} {file : ByteArray} {d : Draft} {v : View} {now : Nat → Int}
    (run : build_chained par output start input = ok (.Ok out,output'))
    (planned : plan_chained par bs rs input.layout input.text_segment input.base = ok (.Ok input.planned))
    (laid : Arranged input.layout (segments input.layout input.text_segment input.base) start.val output.val.length)
    (told : Told (segments input.layout input.text_segment input.base) now output start.val) (rows : Rows (segments input.layout input.text_segment input.base) rs.val bs.val)
    (filled : Filled file d v input (segments input.layout input.text_segment input.base) start.val output' out.val) :
    v.pointers.toList.Perm (rs.val.map (slidePointer (segments input.layout input.text_segment input.base) now)++
      bs.val.map (bindPointer (segments input.layout input.text_segment input.base))) := by
  obtain ⟨moved,each,from_,few,os,ms,perm,listed,moves⟩ := planned_is laid.rising (fun b m => (rows.binds b m).1) (fun r m => (rows.rebases r m).1) rows.few planned
  obtain ⟨fixups,spans,sorted,page,absolute,b,all,spanned,same_,up,size,at_,described⟩ := build_chained_is run
  obtain ⟨l,m,r,is,spanned⟩ := chained_spans_is laid spanned
  generalize s_ : segments input.layout input.text_segment input.base = s at *
  rw [moved] at all
  obtain ⟨gs,made,slid_⟩ := fixups_are each perm listed moves (fun k r o f there move call => by
    subst s_
    have mem := List.mem_of_getElem? there
    exact slid laid told there (rows.rebases r mem).1 (rows.rebases r mem).2.1 move call) all
  have whole_ := same_.trans made
  have back (f : Fixup) (mf : f ∈ sorted.val) : (∃ k e o, Home s f k e o) ∧ f.auth = none := by
    rcases List.mem_append.mp (whole_.subset mf) with mf | mf
    · obtain ⟨k,lt,rfl⟩ := List.mem_iff_getElem.mp mf
      have asks := each.get (i := k) (by have := each.length_eq; omega) lt
      have mem : bs.val[k]'(by have := each.length_eq; omega) ∈ bs.val := List.getElem_mem _
      obtain ⟨h1,h2,h3⟩ := rows.binds _ mem
      exact ⟨home_is h1 h2 asks.place,asks.sign.trans h3⟩
    · obtain ⟨k,lt,rfl⟩ := List.mem_iff_getElem.mp mf
      have move := slid_.get (i := k) (by have := slid_.length_eq; omega) lt
      have mem : rs.val[k]'(by have := slid_.length_eq; omega) ∈ rs.val := List.getElem_mem _
      obtain ⟨h1,h2,h3⟩ := rows.rebases _ mem
      exact ⟨home_is h1 h2 move.place,move.sign.trans h3⟩
  obtain ⟨t,chains,held,fits,inside⟩ := filled.table
  obtain ⟨o1,o2,o3,o4⟩ := filled.others
  have lengths : (l++m++r).length = s.text.val+1+s.data.val.length+1 := by
    have h1 := spanned.before.1
    have h2 := spanned.data.length_eq
    have h3 := spanned.after.1
    simp only [List.length_append]; omega
  have spots {i : Nat} {x : SegmentSpan} {f : Fixup} (there : (l++m++r)[i]? = some x) (mf : f ∈ sorted.val) (within : Within x f) :
      ∃ k e off, i = s.text.val+1+k ∧ Spans s start.val e x ∧ Home s f k e off ∧ _root_.bald_macho_chained.MachoChainedPages.place x f = e.fileoff.val+off-start.val ∧ start.val ≤ e.fileoff.val ∧
        f.offset.val-x.offset.val = off := by
    obtain ⟨⟨k,e,off,home⟩,_⟩ := back f mf
    obtain ⟨at_,span⟩ := within_is laid spanned there home within
    have := (laid.stored e (List.mem_of_getElem? home.1) (by have := home.2.2.2; omega)).1
    have h1 := span.offset
    have h2 := span.place
    have h3 := home.2.1
    refine ⟨k,e,off,at_,span,home,?_,this,by omega⟩
    unfold _root_.bald_macho_chained.MachoChainedPages.place
    omega
  obtain ⟨ps,read,found⟩ := MachoChainedWhole.describe_reads described (v := d.view) (b := file) (t := t) (start := start.val) {
      sorted_ := up
      alone := fun _ f mf => (back f mf).2
      apart_ := fun i j x y f g hx hy ne mf mg wx wy => by
        rw [deref_is,is] at hx hy
        obtain ⟨k,e,o,ix,_,home,p1,s1,_⟩ := spots hx mf wx
        obtain ⟨n,e',o',iy,_,home',p2,s2,_⟩ := spots hy mg wy
        have r1 := home.2.2.2
        have r2 := home'.2.2.2
        rw [p1,p2]
        rcases Nat.lt_or_gt_of_ne (show k ≠ n by omega) with h | h
        · have := (laid.apart _ _ e e' h home.1 home'.1).2; omega
        · have := (laid.apart _ _ e' e h home'.1 home.1).2; omega
      good := fun x mx => by
        rw [deref_is] at mx
        obtain ⟨b,mb,rfl⟩ := from_ x mx
        obtain ⟨known,clean⟩ := rows.names b mb
        exact ⟨clean,by
          simp only
          generalize b.dylib_ordinal.val = n at known
          match n with
          | .ofNat 0 => exact ⟨_,rfl⟩
          | .ofNat (_+1) => exact ⟨_,rfl⟩
          | .negSucc 0 => exact ⟨_,rfl⟩
          | .negSucc 1 => exact ⟨_,rfl⟩
          | .negSucc 2 => exact ⟨_,rfl⟩
          | .negSucc (_+3) => omega⟩
      few := by rw [deref_is,is,lengths]; have := laid.few; have := laid.low; omega }
    filled.arch (size.trans filled.page) (by rw [filled.base.1]; exact filled.base.2) (fun yes => by rw [at_ yes,filled.base.1,← s_]; rfl) held fits inside {
      count := by rw [filled.count,deref_is,is,lengths]
      each := fun i x g hx hg f mf within => by
        rw [deref_is,is] at hx
        obtain ⟨k,e,off,ix,span,home,_,_,is_⟩ := spots hx mf within
        obtain ⟨g',there,h1,h2,h3,h4⟩ := filled.segments k e home.1
        rw [← ix] at there
        cases Option.some.inj (there.symm.trans hg)
        have o := span.offset
        have p := span.place
        have z := congrArg UScalar.val span.size
        have r := home.2.2
        have := h4 (by omega)
        have := (laid.stored e (List.mem_of_getElem? home.1) (by omega)).1
        have := filled.base.1
        refine ⟨by omega,by omega,by omega,?_⟩
        rw [is_,h2,h3]; omega
      kept := fun x hx f mf within l' eight holds => by
        rw [deref_is,is] at hx
        obtain ⟨i,at_⟩ := List.mem_iff_getElem?.mp hx
        obtain ⟨k,e,off,_,_,home,p,low,_⟩ := spots at_ mf within
        rw [p] at holds ⊢
        have := filled.kept e (List.mem_of_getElem? home.1) off home.2.2.2 l' eight holds
        rwa [show start.val+(e.fileoff.val+off-start.val) = e.fileoff.val+off by omega] }
  have are : v.pointers = ps := by
    have read' := filled.read
    unfold MachoLink.Image.tables at read'
    simp only [chains,o1,o2,o3,o4] at read'
    obtain ⟨_,_,read'⟩ := CoreLink.bind_ok.mp read'
    obtain ⟨chained,h0,read'⟩ := CoreLink.bind_ok.mp read'
    obtain ⟨rebased,h1,read'⟩ := CoreLink.bind_ok.mp read'
    obtain ⟨bound,h2,read'⟩ := CoreLink.bind_ok.mp read'
    obtain ⟨weak,h3,read'⟩ := CoreLink.bind_ok.mp read'
    obtain ⟨lazies,h4,read'⟩ := CoreLink.bind_ok.mp read'
    obtain ⟨_,_,read'⟩ := CoreLink.bind_ok.mp read'
    obtain ⟨_,_,read'⟩ := CoreLink.bind_ok.mp read'
    obtain ⟨_,_,read'⟩ := CoreLink.bind_ok.mp read'
    cases read'
    cases labelled h1
    cases labelled h2
    cases labelled h3
    cases labelled h4
    cases Except.ok.inj ((labelled h0).symm.trans read)
    simp
  rw [are]
  refine found.trans ((whole_.map _).trans ?_)
  rw [List.map_append,filled.base.1,deref_is]
  have one : input.planned.binds.val.map (MachoChainedWhole.aimed s.base.val input.planned.imports.val) = bs.val.map (bindPointer s) := by
    refine List.ext_getElem (by simp [each.length_eq]) fun k lt lt' => ?_
    simp only [List.length_map] at lt lt'
    simp only [List.getElem_map]
    exact bind_told rows.one from_ (List.getElem_mem lt') (rows.binds _ (List.getElem_mem lt')).2.2 (each.get lt' lt)
  have two : gs.map (MachoChainedWhole.aimed s.base.val input.planned.imports.val) = rs.val.map (slidePointer s now) := by
    refine List.ext_getElem (by simp [slid_.length_eq]) fun k lt lt' => ?_
    simp only [List.length_map] at lt lt'
    simp only [List.getElem_map]
    exact slide_told (rows.rebases _ (List.getElem_mem lt')).2.2 (slid_.get lt' lt)
  rw [one,two]
  exact List.perm_append_comm
#print axioms chained_read

end MachoSlotChained
