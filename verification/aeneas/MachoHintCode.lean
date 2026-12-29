import MachoHints
import MachoHintSpots
import MachoHintFind
import MachoHintSlot

/-! `ObjectCode`, the code of an object in the image, does what `Lawful` asks: it finds the instructions of a hint where layout has put
their section, reads and stores them there, and knows a slot of the GOT only if dyld merely slides what it holds. -/
open Aeneas Aeneas.Std Result bald_macho_loh
open MachoLink.Meaning (Area)
open MachoHintSpots (Spot field words Free)
open MachoHintFind
namespace MachoHintCode
-- Some steps below are needed in only one of the two overflow modes.
set_option linter.unusedSimpArgs false

/-- What does not change while the hints of an object are carried out, and the bytes of the image before that. -/
structure World where
  inputs : HintInputs
  folds : bald_macho_folds.Folds
  object : bald_macho_ids.ObjectId
  sections : alloc.vec.Vec Row
  /-- Where layout has put each section of the object. -/
  places : bald_macho_ids.InputSectionId → Option bald_macho_core.Placement
  start : List Std.U8

namespace World
variable (w : World)

/-- A code section whose hints are carried out: it has bytes in this part of the file, and doesn't share them. -/
def spot (r : Row) : Option Spot := do
  let k : bald_macho_ids.InputSectionId := UScalar.cast .U32 r.2.2
  let (f,a) ← goes w.inputs.out_secs.val w.places k
  if w.inputs.within.start.val ≤ f.val ∧ f.val < w.inputs.within.end.val ∧ w.folds ⟨w.object,k⟩ = false then
    some ⟨⟨r.1.val,r.2.1.val-r.1.val,a.val⟩,f.val⟩ else none

def spots : List Spot := w.sections.val.filterMap w.spot

/-- The number of `n` bytes at `k`. -/
def number (n k : Nat) : Nat := Stub.unsigned ((w.start.drop k).take n)

/-- What holds of a real link. `cell` knows the cells of the image that hold an address of it. -/
structure Sound (cell : Nat → Option Int) : Prop where
  placed : ∀ k, bald_macho_core.MachoPlacements.get w.inputs.placements ⟨w.object,k⟩ = ok (w.places k)
  sorted : w.sections.val.Pairwise fun r s => r.1.val ≤ s.1.val
  few : ∀ r ∈ w.sections.val, r.2.2.val ≤ Std.U32.max
  /-- Layout gives the sections places of their own. -/
  apart : MachoHintSpots.Apart w.spots
  /-- True of every string in memory. -/
  names : ∀ s ∈ w.inputs.out_secs.val, s.sectname.toByteArray.size ≤ Std.Usize.max
  low : ∀ s ∈ w.spots, s.area.place+s.area.size < 2^62
  /-- A slot that dyld only slides is outside of the code, and holds what it points to. -/
  got : ∀ slot ∈ w.inputs.rebased_slots.keys, ∀ s ∈ w.inputs.out_secs.val, s.zerofill = false → bald_macho_core.OutSec.is_section s .Got = ok true →
    s.addr.val ≤ slot.val → let k := s.offset.val+(slot.val-s.addr.val)
      slot.val < 2^62 ∧ (∀ t ∈ w.spots, k+8 ≤ t.file ∨ t.file+t.area.size ≤ k) ∧ (w.number 8 k ≠ 0 → cell slot.val = some (w.number 8 k : Int))

/-- The state after some hints: only instructions have changed. The section that it remembers is the one that a search would find. -/
structure Fine (x : ObjectCode) : Prop where
  inputs : x.inputs = w.inputs
  folds : x.folds = w.folds
  object : x.object = w.object
  sections : x.sections = w.sections
  length : x.out.bytes.ptr.val.length = w.start.length
  others : ∀ i, Free w.spots i → x.out.bytes.ptr.val[i]? = w.start[i]?
  last : ∀ p, x.last = some p → ∀ a : Std.U64, p.start.val ≤ a.val → a.val < p.next.val →
    after w.inputs.out_secs.val w.places w.sections.val (starts w.sections.val a.val) = some p

def words (x : ObjectCode) : Nat → Nat := MachoHintSpots.words w.spots x.out.bytes.ptr.val

/-- A place is that of the instruction at `a`. -/
def At (p : Place) (q : Area) (a : Nat) : Prop :=
  ∃ s ∈ w.spots, s.area = q ∧ s.Holds a ∧ field w.spots a = some p.field.val ∧ p.field.val+4 ≤ w.start.length ∧ p.pc.val = q.address a

end World

variable {w : World} {cell : Nat → Option Int}

/-! ### Reading and storing -/

private theorem taken (b : Slice Std.U8) (k n : Std.Usize) (room : k.val+n.val ≤ b.val.length) :
    ∃ m s, k+n = ok m ∧ Std.Usize.wrapping_add k n = m ∧
      core.slice.index.SliceIndexRangeUsizeSlice.index {start := k, «end» := m} b = ok s ∧ s.val = (b.val.drop k.val).take n.val := by
  have top : b.val.length ≤ Std.Usize.max := b.property
  obtain ⟨m,add,wrap,is⟩ := Straight.plusSize k n (by omega)
  obtain ⟨s,run,s_is⟩ := Stub.middle b k m (by omega) (by omega)
  exact ⟨m,s,add,wrap,run,by rw [s_is,show m.val-k.val = n.val by omega]⟩

open bald_binary_read.endian in
theorem get32 (s : Slice Std.U8) (four : s.val.length = 4) : ∃ v, ByteOrder.get_at.default (Order.Insts.Bald_binary_readEndianByteOrder false)
    U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError s 0#usize = ok v ∧ v.val = Stub.unsigned s.val := by
  obtain ⟨m,t,add,wrap,run,t_is⟩ := taken s 0#usize 4#usize (by rw [four]; decide)
  have t_is : t.val = s.val := by rw [t_is]; simp [four]
  obtain ⟨a,made,a_is⟩ := Stub.four t (by rw [t_is,four])
  refine ⟨core.num.U32.from_le_bytes a,?_,by rw [Stub.word32,a_is,t_is]⟩
  simp only [ByteOrder.get_at.default,U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError.SIZE,
    core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice,add,wrap,run,lift,bind_ok]
  change Std.bind (core.array.TryFromArrayCopySlice.try_from 4#usize core.marker.CopyU8 t) _ = _
  rw [made]
  simp only [bind_ok,Order.Insts.Bald_binary_readEndianByteOrder.ENDIAN,Bool.false_eq_true,ite_false,
    U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError.from_bytes]

open bald_binary_read.endian in
theorem get64 (s : Slice Std.U8) (eight : s.val.length = 8) : ∃ v, ByteOrder.get_at.default (Order.Insts.Bald_binary_readEndianByteOrder false)
    U64.Insts.Bald_binary_readEndianIntArrayU88TryFromSliceError s 0#usize = ok v ∧ v.val = Stub.unsigned s.val := by
  obtain ⟨m,t,add,wrap,run,t_is⟩ := taken s 0#usize 8#usize (by rw [eight]; decide)
  have t_is : t.val = s.val := by rw [t_is]; simp [eight]
  obtain ⟨a,made,a_is⟩ := Stub.array (n := 8#usize) t (by rw [t_is,eight]; rfl)
  refine ⟨core.num.U64.from_le_bytes a,?_,by rw [Stub.word64,a_is,t_is]⟩
  simp only [ByteOrder.get_at.default,U64.Insts.Bald_binary_readEndianIntArrayU88TryFromSliceError.SIZE,
    core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice,add,wrap,run,lift,bind_ok]
  change Std.bind (core.array.TryFromArrayCopySlice.try_from 8#usize core.marker.CopyU8 t) _ = _
  rw [made]
  simp only [bind_ok,Order.Insts.Bald_binary_readEndianByteOrder.ENDIAN,Bool.false_eq_true,ite_false,
    U64.Insts.Bald_binary_readEndianIntArrayU88TryFromSliceError.from_bytes]

theorem word_is (x : ObjectCode) (p : Place) (room : p.field.val+4 ≤ x.out.bytes.ptr.val.length) :
    ∃ v, ObjectCode.Insts.Bald_macho_lohCode.word x p = ok v ∧ v.val = LeFields.word x.out.bytes.ptr.val p.field.val := by
  obtain ⟨m,s,add,wrap,run,s_is⟩ := taken x.out.bytes.ptr p.field 4#usize room
  have four : s.val.length = 4 := by rw [s_is]; simp; omega
  unfold ObjectCode.Insts.Bald_macho_lohCode.word bald_parallel_write.image.ImageMut.Insts.CoreOpsIndexIndexRangeUsizeSliceU8.index
  simp only [add,wrap,run,lift,bind_ok]
  obtain ⟨v,read,v_is⟩ := get32 s four
  exact ⟨v,read,by rw [v_is,s_is]; rfl⟩

theorem put_is (x : ObjectCode) (p : Place) (v : Std.U32) (room : p.field.val+4 ≤ x.out.bytes.ptr.val.length) :
    ∃ y, ObjectCode.Insts.Bald_macho_lohCode.put x p v = ok y ∧ y.inputs = x.inputs ∧ y.folds = x.folds ∧ y.object = x.object ∧
      y.sections = x.sections ∧ y.last = x.last ∧ y.out.bytes.ptr.val = LeFields.set x.out.bytes.ptr.val p.field.val v := by
  obtain ⟨n,a,back,r,add,wrap,cut,copy,done,is⟩ := LeFields.put x.out.bytes.ptr p.field v room
  unfold ObjectCode.Insts.Bald_macho_lohCode.put bald_binary_read.endian.ByteOrder.put_at.default
  have seen : Array.Insts.CoreConvertAsRefSlice.as_ref (core.num.U32.to_le_bytes v) = ok (LeFields.bytes v) := rfl
  change core.slice.index.SliceIndexRangeUsizeSlice.index_mut _ _ = _ at cut
  simp only [U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError.SIZE,add,wrap,lift,bind_ok,
    bald_parallel_write.image.ImageMut.Insts.CoreOpsIndexIndexMutRangeUsizeSliceU8.index_mut,cut,uncurry,
    bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder.ENDIAN,Bool.false_eq_true,ite_false,
    U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError.to_bytes,Array.Insts.CoreConvertAsRefSlice,seen,copy,done]
  exact ⟨_,rfl,rfl,rfl,rfl,rfl,rfl,is⟩

/-! ### Slots -/

/-- A slot that is outside of the code still holds what it held at first. -/
theorem outside {x : ObjectCode} (fine : w.Fine x) {k : Nat} (apart : ∀ t ∈ w.spots, k+8 ≤ t.file ∨ t.file+t.area.size ≤ k) :
    (x.out.bytes.ptr.val.drop k).take 8 = (w.start.drop k).take 8 := by
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_take,List.getElem?_drop]
  split_ifs with h
  · refine fine.others _ fun a j at_ => ?_
    obtain ⟨_,t,mem,holds,rfl⟩ := MachoHintSpots.field_some at_
    have := apart t mem
    unfold Spot.Holds at holds; omega
  · rfl

theorem got_known {s : bald_macho_core.OutSec} (few : s.sectname.toByteArray.size ≤ Std.Usize.max) :
    ∃ b, bald_macho_core.OutSec.is_section s .Got = ok b := by
  have run : ∃ t, alloc.string.String.Insts.CoreOpsDerefDerefStr.deref s.sectname = ok t := by
    unfold alloc.string.String.Insts.CoreOpsDerefDerefStr.deref alloc.string.String.Insts.CoreBorrowBorrowStr.borrow
    exact ⟨_,dite_eq_left (by simpa using few)⟩
  obtain ⟨t,run⟩ := run
  simp only [bald_macho_core.OutSec.is_section,run,bind_ok,bald_macho_types.SectionKind.is,bald_macho_types.SectionKind.name,
    core.str.traits.PartialEqStr.eq]
  exact ⟨_,rfl⟩

theorem pointer_is (sound : w.Sound cell) {x : ObjectCode} (fine : w.Fine x) (slot : Std.U64) :
    ∃ o, ObjectCode.Insts.Bald_macho_lohCode.pointer x slot = ok o ∧
      ∀ t, o = some t → slot.val < 2^62 ∧ cell slot.val = some (t.val : Int) := by
  have has := std.collections.hash.set.HashSet.contains.spec (core.borrow.Borrow.Blanket Std.U64) core.cmp.EqU64
    x.inputs.rebased_slots slot id (fun _ _ => rfl) (fun y => rfl)
  unfold ObjectCode.Insts.Bald_macho_lohCode.pointer
  rw [has,bind_ok]
  by_cases mem : slot ∈ x.inputs.rebased_slots.keys
  swap
  · exact ⟨none,by simp [mem],by simp⟩
  obtain ⟨o,run,o_is⟩ := MachoHintSlot.location_is x.out.bytes.ptr.len x.inputs.out_secs slot
  simp only [List.map_id,mem,decide_true,ite_true,bald_parallel_write.image.ImageMut.len,bald_parallel_write.SharedMut.impl.len,bind_ok,run]
  cases o with
  | none => exact ⟨none,by simp [core.option.Try.branch,core.option.FromResidual.from_residual],by simp⟩
  | some p =>
  obtain ⟨f,s⟩ := p
  obtain ⟨there,filled,before,f_is,room⟩ := o_is f s rfl
  obtain ⟨b,got⟩ := got_known (sound.names s (fine.inputs ▸ there))
  simp only [core.option.Try.branch,bind_ok]
  change ∃ o, Std.bind (bald_macho_core.OutSec.is_section s .Got) _ = ok o ∧ _
  rw [got,bind_ok]
  cases b with
  | false => exact ⟨none,by simp,by simp⟩
  | true =>
  have eq := fine.inputs
  obtain ⟨small,apart,holds⟩ := sound.got slot (eq ▸ mem) s (eq ▸ there) filled got before
  obtain ⟨m,t,add,wrap,cut,t_is⟩ := taken x.out.bytes.ptr f 8#usize room
  have t_is : t.val = (w.start.drop (s.offset.val+(slot.val-s.addr.val))).take 8 := by
    rw [t_is,f_is]; exact outside fine apart
  have eight : t.val.length = 8 := by
    have : f.val+8 ≤ x.out.bytes.ptr.val.length := room
    have := fine.length
    rw [t_is]; simp; omega
  obtain ⟨v,read,v_is⟩ := get64 t eight
  have v_is : v.val = w.number 8 (s.offset.val+(slot.val-s.addr.val)) := by rw [v_is,t_is]; rfl
  simp only [ite_true,add,wrap,lift,bind_ok,bald_parallel_write.image.ImageMut.Insts.CoreOpsIndexIndexRangeUsizeSliceU8.index,cut,read,
    core.bool.Bool.then_some]
  by_cases zero : v = 0#u64
  · exact ⟨none,by simp [zero],by simp⟩
  · refine ⟨some v,by simp [zero],?_⟩
    rintro _ ⟨⟩
    refine ⟨small,?_⟩
    rw [v_is]
    exact holds (by rw [← v_is]; exact fun e => zero (UScalar.eq_of_val_eq e))

/-! ### Finding instructions -/

private theorem argument (args : Std.Array Std.U64 3#usize) (i : Std.Usize) (h : i.val < 3) :
    Std.Array.index_usize args i = ok args.val[i.val]! := by
  have size : args.val.length = 3 := args.property
  obtain ⟨x,run,is⟩ := Straight.result (Std.Array.index_usize_spec args i (by change i.val < args.val.length; omega))
  rw [run,is,getElem!_pos args.val i.val (by omega)]

/-- The section of an address, as a search would find it. -/
private def next (w : World) (args : Std.Array Std.U64 3#usize) : Option Placed :=
  after w.inputs.out_secs.val w.places w.sections.val (starts w.sections.val args.val[0]!.val)

/-- The section that is remembered next is the one that a search finds, whether there is one or not. -/
private theorem searched (sound : w.Sound cell) {x : ObjectCode} (fine : w.Fine x) (args : Std.Array Std.U64 3#usize) :
    ∃ b : Bool, core.option.Option.is_none_or CodeObjectCode.locate.closure.Insts.CoreOpsFunctionFnOnceTupleShared3PlacedBool x.last args = ok b ∧
      (if b then Placed.find x.inputs (alloc.vec.Vec.deref x.sections) x.object args.val[0]! else ok x.last) = ok (next w args) := by
  have found : Placed.find x.inputs (alloc.vec.Vec.deref x.sections) x.object args.val[0]! = ok (next w args) := by
    rw [fine.inputs,fine.sections,fine.object]
    have same : (alloc.vec.Vec.deref w.sections).val = w.sections.val := by simp [alloc.vec.Vec.deref]
    have := find_is sound.placed (alloc.vec.Vec.deref w.sections) (by rw [same]; exact sound.sorted) (by rw [same]; exact sound.few) args.val[0]!
    rwa [same] at this
  have zero : Std.Array.index_usize args 0#usize = ok args.val[0]! := argument args 0#usize (by decide)
  have kept := fun p h => fine.last p h args.val[0]!
  change ∀ p, x.last = some p → _ → _ → next w args = some p at kept
  generalize args.val[0]! = a at zero found kept
  cases last : x.last with
  | none => exact ⟨true,rfl,by simpa using found⟩
  | some p =>
    simp only [core.option.Option.is_none_or,CodeObjectCode.locate.closure.Insts.CoreOpsFunctionFnOnceTupleShared3PlacedBool.call_once,
      zero,bind_ok]
    by_cases low : a < p.start
    · exact ⟨true,by rw [ite_eq_left low],by simpa using found⟩
    · by_cases high : a ≥ p.next
      · exact ⟨true,by rw [ite_eq_right low,decide_eq_true high],by simpa using found⟩
      · refine ⟨false,by rw [ite_eq_right low,decide_eq_false high],?_⟩
        rw [kept p last (Nat.le_of_not_lt low) (Nat.lt_of_not_le high)]
        rfl

/-- An instruction that `Placed::locate` gives is in a section whose hints are carried out. -/
private theorem at_place {x : ObjectCode} (fine : w.Fine x) (sound : w.Sound cell) {args} {p : Placed} (n : next w args = some p) {f pc : Std.U64}
    (out : p.output = some (f,pc)) (inside : w.inputs.within.start.val ≤ f.val ∧ f.val < w.inputs.within.end.val)
    (own : w.folds ⟨w.object,p.section⟩ = false) :
    ∃ q, ∀ a y, Placed.locate p (f,pc) x.out.bytes.ptr.len a = ok (some y) → w.At y q a.val := by
  obtain ⟨k,row,sec,goes_⟩ := after_row n
  have mem : (⟨⟨p.start.val,p.end.val-p.start.val,pc.val⟩,f.val⟩ : Spot) ∈ w.spots := by
    refine List.mem_filterMap.mpr ⟨_,row,?_⟩
    simp only [World.spot,← sec,← goes_,out,Option.bind_eq_bind,Option.bind_some,inside,own,and_self,ite_true]
  refine ⟨_,fun a y run => ⟨_,mem,rfl,?_⟩⟩
  obtain ⟨o,run',is⟩ := locate_is p f pc x.out.bytes.ptr.len a
  rw [run] at run'
  obtain ⟨whole,low,high,field_,room,pc_⟩ := is y (by simpa using run'.symm)
  have holds : Spot.Holds ⟨⟨p.start.val,p.end.val-p.start.val,pc.val⟩,f.val⟩ a.val := ⟨low,by dsimp only; omega⟩
  refine ⟨holds,?_,by have := fine.length; have : x.out.bytes.ptr.len.val = x.out.bytes.ptr.val.length := rfl; omega,pc_⟩
  rw [MachoHintSpots.field_at sound.apart mem holds whole,field_]

theorem located (sound : w.Sound cell) {x : ObjectCode} (fine : w.Fine x) (args : Std.Array Std.U64 3#usize) (three : Bool) :
    ∃ o, ObjectCode.Insts.Bald_macho_lohCode.locate x args three = ok (o,{ x with last := next w args }) ∧
      ∀ ps, o = some ps → ∃ q, w.At ps.first q args.val[0]!.val ∧ w.At ps.second q args.val[1]!.val ∧ ps.third.isSome = three ∧
        ∀ p, ps.third = some p → w.At p q args.val[2]!.val := by
  obtain ⟨b,asked,found⟩ := searched sound fine args
  have a0 := argument args 0#usize (by decide)
  have a1 := argument args 1#usize (by decide)
  have a2 := argument args 2#usize (by decide)
  simp only [show (0#usize : Std.Usize).val = 0 from rfl,show (1#usize : Std.Usize).val = 1 from rfl,
    show (2#usize : Std.Usize).val = 2 from rfl] at a0 a1 a2
  unfold ObjectCode.Insts.Bald_macho_lohCode.locate
  simp only [core.option.Option.as_ref,asked,a0,bind_ok,found]
  cases n : next w args with
  | none => exact ⟨none,by simp [core.option.Try.branch,core.option.FromResidual.from_residual],by simp⟩
  | some p =>
  simp only [core.option.Try.branch,bind_ok]
  cases out : p.output with
  | none => exact ⟨none,by simp [core.option.FromResidual.from_residual],by simp⟩
  | some r =>
  obtain ⟨f,pc⟩ := r
  have range : core.ops.range.Range.contains core.cmp.PartialOrdU64 core.cmp.PartialOrdU64 core.cmp.PartialOrdU64 x.inputs.within f =
      ok (decide (x.inputs.within.start.val ≤ f.val ∧ f.val < x.inputs.within.end.val)) := by
    unfold core.ops.range.Range.contains
    change Std.bind (ok (decide (x.inputs.within.start.val ≤ f.val))) _ = _
    rw [bind_ok]
    by_cases h : x.inputs.within.start.val ≤ f.val
    · simp only [h,decide_true,Bool.not_true,Bool.false_eq_true,ite_false,true_and]; rfl
    · simp [h]
  simp only [bind_ok]
  change ∃ o, Std.bind (core.ops.range.Range.contains _ _ _ x.inputs.within f) _ = _ ∧ _
  rw [range,bind_ok]
  by_cases inside : x.inputs.within.start.val ≤ f.val ∧ f.val < x.inputs.within.end.val
  swap
  · exact ⟨none,by simp only [inside,decide_false,Bool.false_eq_true,ite_false],by simp⟩
  simp only [inside,decide_true,ite_true,and_self,bald_macho_ids.AtomId.new,bald_macho_folds.Folds.contains_key,bind_ok]
  cases own : x.folds ⟨x.object,p.section⟩ with
  | true => exact ⟨none,by simp,by simp⟩
  | false =>
  obtain ⟨q,at_⟩ := at_place fine sound n out (fine.inputs ▸ inside) (fine.folds ▸ fine.object ▸ own)
  have len : bald_parallel_write.image.ImageMut.len { bytes := { ptr := x.out.bytes.ptr, len := x.out.bytes.len, borrow := () } } =
    ok x.out.bytes.ptr.len := rfl
  obtain ⟨o0,run0,_⟩ := locate_is p f pc x.out.bytes.ptr.len args.val[0]!
  obtain ⟨o1,run1,_⟩ := locate_is p f pc x.out.bytes.ptr.len args.val[1]!
  obtain ⟨o2,run2,_⟩ := locate_is p f pc x.out.bytes.ptr.len args.val[2]!
  simp only [Bool.false_eq_true,ite_false,len,a1,a2,run0,run1,run2,bind_ok]
  cases o0 with
  | none => exact ⟨none,by simp [core.option.FromResidual.from_residual],by simp⟩
  | some y0 =>
  cases o1 with
  | none => exact ⟨none,by simp [core.option.FromResidual.from_residual],by simp⟩
  | some y1 =>
  cases three with
  | false =>
    refine ⟨some ⟨y0,y1,none⟩,by simp,?_⟩
    rintro _ ⟨⟩
    exact ⟨q,at_ _ _ run0,at_ _ _ run1,rfl,by simp⟩
  | true =>
  cases o2 with
  | none => exact ⟨none,by simp [core.option.FromResidual.from_residual],by simp⟩
  | some y2 =>
    refine ⟨some ⟨y0,y1,some y2⟩,by simp,?_⟩
    rintro _ ⟨⟩
    refine ⟨q,at_ _ _ run0,at_ _ _ run1,rfl,?_⟩
    rintro _ ⟨⟩
    exact at_ _ _ run2

/-! ### All of it -/

/-- **`ObjectCode` does what `Lawful` asks.** -/
theorem code_lawful (sound : w.Sound cell) :
    MachoHints.Lawful ObjectCode.Insts.Bald_macho_lohCode w.Fine w.words (fun q => ∃ s ∈ w.spots, s.area = q) cell w.At where
  at_ := by
    rintro p q a ⟨s,mem,rfl,holds,_,_,pc⟩
    have := sound.low s mem
    unfold Spot.Holds at holds
    refine ⟨⟨s,mem,rfl⟩,⟨holds.1,by omega⟩,pc,?_⟩
    rw [pc]; unfold Area.address; omega
  locate x args three fine := by
    obtain ⟨o,run,is⟩ := located sound fine args three
    refine ⟨o,_,run,{ fine with last := fun p h a low high => ?_ },rfl,is⟩
    exact after_stays sound.sorted h low high
  word x p q a fine h := by
    obtain ⟨s,mem,_,_,at_,room,_⟩ := h
    obtain ⟨v,run,is⟩ := word_is x p (by rw [fine.length]; exact room)
    exact ⟨v,run,by rw [is,World.words,MachoHintSpots.words,at_]; rfl⟩
  put x p q a v fine h := by
    obtain ⟨s,mem,_,_,at_,room,_⟩ := h
    have room : p.field.val+4 ≤ x.out.bytes.ptr.val.length := by rw [fine.length]; exact room
    obtain ⟨y,run,i,f,o,s_,l,bytes⟩ := put_is x p v room
    refine ⟨y,run,⟨i.trans fine.inputs,f.trans fine.folds,o.trans fine.object,s_.trans fine.sections,?_,fun k free => ?_,
      l ▸ fine.last⟩,?_⟩
    · rw [bytes,LeFields.set_length,fine.length]
    · rw [bytes,LeFields.set_other _ _ _ _ room (free a _ at_)]; exact fine.others k free
    · unfold World.words; rw [bytes]; exact MachoHintSpots.words_set sound.apart at_ _ room v
  pointer x slot fine := pointer_is sound fine slot

#print axioms code_lawful
end MachoHintCode
