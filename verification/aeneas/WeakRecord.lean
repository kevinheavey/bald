import LeFields
import PeIncrWeakFrontier

/-! A stored weak candidate reads back as itself. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_incr_weak_frontier
namespace WeakRecord

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

abbrev Bytes := List Std.U8

def b32 (v : Std.U32) : Bytes := (core.num.U32.to_le_bytes v).val
def b128 (v : Std.U128) : Bytes := (core.num.U128.to_le_bytes v).val

theorem l32 (v : Std.U32) : (b32 v).length = 4 := by simp [b32]
theorem l128 (v : Std.U128) : (b128 v).length = 16 := by simp [b128]

private theorem castNat {n m : Nat} (h : n = m) (b : BitVec n) : (b.cast h).toNat = b.toNat := by subst h; rfl

theorem from32 (a : Std.Array Std.U8 4#usize) (v : Std.U32) (h : a.val = b32 v) : core.num.U32.from_le_bytes a = v := by
  apply UScalar.eq_of_val_eq
  rw [Stub.word32,h]
  have same : (LeFields.bytes v).val = b32 v := by simp [LeFields.bytes,b32,Array.to_slice]
  rw [← same]; exact LeFields.bytes_value v

theorem from128 (a : Std.Array Std.U8 16#usize) (v : Std.U128) (h : a.val = b128 v) : core.num.U128.from_le_bytes a = v := by
  apply UScalar.eq_of_val_eq
  change ((BitVec.fromLEBytes (a.val.map Std.U8.bv)).cast (by simp) : BitVec 128).toNat = _
  rw [castNat,h]
  have is : b128 v = v.bv.toLEBytes.map (@UScalar.mk .U8) := by simp [b128,core.num.U128.to_le_bytes]
  have same : (v.bv.toLEBytes.map (@UScalar.mk .U8)).map Std.U8.bv = v.bv.toLEBytes := by
    rw [List.map_map]; exact List.map_id _
  rw [is,same,BitVec.fromLEBytes_toLEBytes (by decide)]
  simp

theorem whole {n : Std.Usize} (s : Slice Std.U8) (h : s.val.length = n.val) :
    ∃ a : Std.Array Std.U8 n, core.array.TryFromArrayCopySlice.try_from n core.marker.CopyU8 s = ok (.Ok a) ∧ a.val = s.val := by
  have h' : s.length = n := by simp [Slice.length,h]
  refine ⟨.from s.val (by simp [h]),?_,by simp⟩
  unfold core.array.TryFromArrayCopySlice.try_from
  exact dite_eq_left h'

/-- The bytes from `k` on start with `v`. -/
def At (s : Bytes) (k : Nat) (v : Bytes) : Prop := (s.drop k).take v.length = v ∧ k + v.length ≤ s.length

theorem At.here (a v b : Bytes) (k : Nat) (h : a.length = k) : At (a ++ (v ++ b)) k v := by
  subst h; exact ⟨by simp,by simp⟩

theorem At.split {s : Bytes} (a v b : Bytes) (k : Nat) (e : s = a ++ (v ++ b)) (h : a.length = k) : At s k v := e ▸ At.here a v b k h

theorem read32 (s : Slice Std.U8) (k : Std.Usize) (v : Std.U32) (h : At s.val k.val (b32 v)) :
    source.Candidate.decode.closure.Insts.CoreOpsFunctionFnTupleUsizeOptionU32.call s k = ok (some v) := by
  obtain ⟨is,room⟩ := h
  rw [l32] at is room
  have cap := s.property
  have top := Std.Usize.checked_add_bv_spec k 4#usize
  obtain ⟨e,add,ise⟩ : ∃ e, Std.Usize.checked_add k 4#usize = some e ∧ e.val = k.val + 4 := by
    cases r : Std.Usize.checked_add k 4#usize with
    | none => rw [r] at top; simp at top; omega
    | some e => rw [r] at top; exact ⟨e,rfl,by simpa using top.2.1⟩
  have get : core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) s {start := k, «end» := e} =
      ok (some (.from (s.val.slice k.val e.val) (by scalar_tac))) := by
    have : k ≤ e ∧ e.val ≤ s.length := ⟨by change k.val ≤ e.val; omega,by change e.val ≤ s.val.length; omega⟩
    simp only [core.slice.Slice.get,core.slice.index.SliceIndexRangeUsizeSlice.get,this,and_self,ite_true]
  have cut : (Slice.from (s.val.slice k.val e.val) (by scalar_tac) : Slice Std.U8).val = b32 v := by
    simp only [Slice.from_val,List.slice,ise]; rw [show k.val + 4 - k.val = 4 by omega]; exact is
  obtain ⟨a,copy,isa⟩ := whole (n := 4#usize) (Slice.from (s.val.slice k.val e.val) (by scalar_tac)) (by rw [cut,l32]; rfl)
  have little : bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder.ENDIAN false = .Little := by
    simp [bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder.ENDIAN]
  simp only [source.Candidate.decode.closure.Insts.CoreOpsFunctionFnTupleUsizeOptionU32.call,
    bald_binary_read.endian.ByteOrder.read.default,bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder,
    little,bind_ok,bald_binary_read.endian.Endian.read,U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError.SIZE,lift,add,
    core.option.Try.branch,get,core.convert.TryInto.Blanket.try_into,
    Array.Insts.CoreConvertTryFromShared0SliceTryFromSliceError,copy,core.result.Result.ok,
    U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError.from_bytes]
  rw [from32 a v (isa.trans cut)]

def magic : Bytes := [80#u8,87#u8,69#u8,65#u8,75#u8,70#u8,82#u8,78#u8]

/-- The kind, the value and the section of a source. -/
def parts : source.Source → Std.U8 × Std.U32 × Std.U128
  | .Absolute v => (0#u8,v,0#u128)
  | .Section s o => (1#u8,o,s)
  | .Undefined => (2#u8,0#u32,0#u128)

def flag (b : Bool) : Std.U8 := if b then 1#u8 else 0#u8

/-- The record of a candidate. -/
def layout (c : source.Candidate) : Bytes :=
  magic ++ (b32 c.owner ++ (b32 c.symbol ++ (b32 c.target ++ (b128 c.fallback ++ ([flag c.public] ++ ([(parts c.source).1] ++
    (b32 (parts c.source).2.1 ++ b128 (parts c.source).2.2)))))))

theorem layout_length (c : source.Candidate) : (layout c).length = 58 := by
  simp [layout,magic,l32,l128]

theorem extend (v : alloc.vec.Vec Std.U8) (s : Slice Std.U8) (room : v.val.length + s.val.length ≤ 60) :
    ∃ r, alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s = ok r ∧ r.val = v.val ++ s.val :=
  Straight.result (alloc.vec.Vec.extend_from_slice_spec core.clone.CloneU8 v s (by intros; rfl) (by scalar_tac))

theorem push (v : alloc.vec.Vec Std.U8) (x : Std.U8) (room : v.val.length ≤ 60) :
    ∃ r, alloc.vec.Vec.push v x = ok r ∧ r.val = v.val ++ [x] :=
  Straight.result (alloc.vec.Vec.push_spec v x (by scalar_tac))

theorem slice32 (v : Std.U32) : (Array.to_slice (core.num.U32.to_le_bytes v)).val = b32 v := by simp [Array.to_slice,b32]
theorem slice128 (v : Std.U128) : (Array.to_slice (core.num.U128.to_le_bytes v)).val = b128 v := by simp [Array.to_slice,b128]

/-- Encoding never fails, and writes the record. -/
theorem encoded (c : source.Candidate) : ∃ r, source.Candidate.encode c = ok r ∧ r.val = layout c := by
  let m : Slice Std.U8 := Array.to_slice (Array.make 8#usize magic (by simp [magic]))
  have ism : m.val = magic := by simp [m,Array.to_slice,magic]
  obtain ⟨v0,r0,i0⟩ := Straight.result (alloc.slice.Slice.to_vec_spec core.clone.CloneU8 m (by intros; rfl))
  have i0 : v0.val = magic := by rw [← ism,i0]; rfl
  obtain ⟨v1,r1,i1⟩ := extend v0 (Array.to_slice (core.num.U32.to_le_bytes c.owner)) (by rw [i0,slice32]; simp [magic,l32])
  rw [i0,slice32] at i1
  obtain ⟨v2,r2,i2⟩ := extend v1 (Array.to_slice (core.num.U32.to_le_bytes c.symbol)) (by rw [i1,slice32]; simp [magic,l32])
  rw [i1,slice32] at i2
  obtain ⟨v3,r3,i3⟩ := extend v2 (Array.to_slice (core.num.U32.to_le_bytes c.target)) (by rw [i2,slice32]; simp [magic,l32])
  rw [i2,slice32] at i3
  obtain ⟨v4,r4,i4⟩ := extend v3 (Array.to_slice (core.num.U128.to_le_bytes c.fallback)) (by rw [i3,slice128]; simp [magic,l32,l128])
  rw [i3,slice128] at i4
  have isp : core.convert.num.FromU8Bool.from c.public = flag c.public := by cases c.public <;> rfl
  obtain ⟨v5,r5,i5⟩ := push v4 (flag c.public) (by rw [i4]; simp [magic,l32,l128])
  rw [i4] at i5
  obtain ⟨v6,r6,i6⟩ := push v5 (parts c.source).1 (by rw [i5]; simp [magic,l32,l128])
  rw [i5] at i6
  obtain ⟨v7,r7,i7⟩ := extend v6 (Array.to_slice (core.num.U32.to_le_bytes (parts c.source).2.1)) (by rw [i6,slice32]; simp [magic,l32,l128])
  rw [i6,slice32] at i7
  obtain ⟨v8,r8,i8⟩ := extend v7 (Array.to_slice (core.num.U128.to_le_bytes (parts c.source).2.2)) (by rw [i7,slice128]; simp [magic,l32,l128])
  rw [i7,slice128] at i8
  refine ⟨v8,?_,by rw [i8]; simp [layout,List.append_assoc]⟩
  have split : (match c.source with
      | source.Source.Absolute value1 => ok (0#u8, value1, 0#u128)
      | source.Source.Section section1 offset => ok (1#u8, offset, section1)
      | source.Source.Undefined => ok (2#u8, 0#u32, 0#u128)) = ok (parts c.source) := by cases c.source <;> rfl
  rw [source.Candidate.encode]
  simp only [lift,bind_ok]
  refine (Straight.pass r0 _).trans ?_
  simp only [r1,r2,r3,r4,bind_ok,isp,r5]
  refine (Straight.pass split _).trans ?_
  simp only [uncurry,r6,r7,bind_ok]
  exact r8

theorem range128 (s : Slice Std.U8) (j k : Std.Usize) (v : Std.U128) (h : At s.val j.val (b128 v)) (wide : k.val = j.val + 16) :
    ∃ (r : Slice Std.U8) (a : Std.Array Std.U8 16#usize),
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) s {start := j, «end» := k} = ok r ∧
      core.array.TryFromArrayCopySlice.try_from 16#usize core.marker.CopyU8 r = ok (.Ok a) ∧ core.num.U128.from_le_bytes a = v := by
  obtain ⟨is,room⟩ := h
  rw [l128] at is room
  obtain ⟨r,run,isr⟩ := Stub.middle s j k (by omega) (by omega)
  rw [wide,show j.val + 16 - j.val = 16 by omega,is] at isr
  obtain ⟨a,copy,isa⟩ := whole (n := 16#usize) r (by rw [isr,l128]; rfl)
  exact ⟨r,a,run,copy,from128 a v (isa.trans isr)⟩

/-- Every candidate reads back as itself. -/
theorem restored (c : source.Candidate) : ∃ r, source.Candidate.encode c = ok r ∧ source.Candidate.decode r.slice = ok (some c) := by
  obtain ⟨r,run,is⟩ := encoded c
  refine ⟨r,run,?_⟩
  let s : Slice Std.U8 := r.slice
  have is : s.val = layout c := is
  change source.Candidate.decode s = _
  have len : s.val.length = 58 := by rw [is,layout_length]
  have size : (Slice.len s != 58#usize) = false := by
    have : Slice.len s = 58#usize := by apply UScalar.eq_of_val_eq; simp [len]
    simp [this]
  have a0 : At s.val 0 magic := At.split [] _ _ 0 is rfl
  have a8 : At s.val 8 (b32 c.owner) := At.split magic _ _ 8 is rfl
  have a12 : At s.val 12 (b32 c.symbol) := At.split (magic ++ b32 c.owner) _
    (b32 c.target ++ (b128 c.fallback ++ ([flag c.public] ++ ([(parts c.source).1] ++ (b32 (parts c.source).2.1 ++ b128 (parts c.source).2.2)))))
    12 (by rw [is]; simp only [layout,List.append_assoc]) (by simp [magic,l32])
  have a16 : At s.val 16 (b32 c.target) := At.split (magic ++ (b32 c.owner ++ b32 c.symbol)) _
    (b128 c.fallback ++ ([flag c.public] ++ ([(parts c.source).1] ++ (b32 (parts c.source).2.1 ++ b128 (parts c.source).2.2))))
    16 (by rw [is]; simp only [layout,List.append_assoc]) (by simp [magic,l32])
  have a20 : At s.val 20 (b128 c.fallback) := At.split (magic ++ (b32 c.owner ++ (b32 c.symbol ++ b32 c.target))) _
    ([flag c.public] ++ ([(parts c.source).1] ++ (b32 (parts c.source).2.1 ++ b128 (parts c.source).2.2)))
    20 (by rw [is]; simp only [layout,List.append_assoc]) (by simp [magic,l32])
  have a36 : At s.val 36 [flag c.public] := At.split (magic ++ (b32 c.owner ++ (b32 c.symbol ++ (b32 c.target ++ b128 c.fallback)))) _
    ([(parts c.source).1] ++ (b32 (parts c.source).2.1 ++ b128 (parts c.source).2.2))
    36 (by rw [is]; simp only [layout,List.append_assoc]) (by simp [magic,l32,l128])
  have a37 : At s.val 37 [(parts c.source).1] := At.split
    (magic ++ (b32 c.owner ++ (b32 c.symbol ++ (b32 c.target ++ (b128 c.fallback ++ [flag c.public]))))) _
    (b32 (parts c.source).2.1 ++ b128 (parts c.source).2.2)
    37 (by rw [is]; simp only [layout,List.append_assoc]) (by simp [magic,l32,l128])
  have a38 : At s.val 38 (b32 (parts c.source).2.1) := At.split
    (magic ++ (b32 c.owner ++ (b32 c.symbol ++ (b32 c.target ++ (b128 c.fallback ++ ([flag c.public] ++ [(parts c.source).1])))))) _
    (b128 (parts c.source).2.2)
    38 (by rw [is]; simp only [layout,List.append_assoc]) (by simp [magic,l32,l128])
  have a42 : At s.val 42 (b128 (parts c.source).2.2) := At.split
    (magic ++ (b32 c.owner ++ (b32 c.symbol ++ (b32 c.target ++ (b128 c.fallback ++ ([flag c.public] ++ ([(parts c.source).1] ++
      b32 (parts c.source).2.1))))))) _ []
    42 (by rw [is]; simp only [layout,List.append_assoc,List.append_nil]) (by simp [magic,l32,l128])
  have byte (k : Std.Usize) (x : Std.U8) (h : At s.val k.val [x]) : Slice.index_usize s k = ok x := by
    obtain ⟨is,room⟩ := h
    have small : k.val < s.val.length := by simpa using room
    obtain ⟨y,run,isy⟩ := Straight.result (Slice.index_usize_spec s k small)
    rw [run,isy]
    congr 1
    rw [List.drop_eq_getElem_cons small,show ([x] : Bytes).length = 0 + 1 from rfl,List.take_succ_cons] at is
    exact (List.cons.inj is).1
  let m : Slice Std.U8 := .from (s.val.slice 0 (8#usize).val) (by scalar_tac)
  have get : core.slice.Slice.get (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) s {«end» := 8#usize} = ok (some m) := by
    have : (8#usize : Std.Usize).val ≤ s.length := by change 8 ≤ s.val.length; omega
    simp only [core.slice.Slice.get,core.slice.index.SliceIndexRangeToUsizeSlice.get]
    exact ite_eq_left this
  have ism : m.val = magic := by simpa [m,List.slice,magic] using a0.1
  have mark : core.cmp.impls.PartialEqShared.ne (Slice.Insts.CoreCmpPartialEqArray 8#usize core.cmp.PartialEqU8) m
      (Array.make 8#usize [80#u8, 87#u8, 69#u8, 65#u8, 75#u8, 70#u8, 82#u8, 78#u8]) = ok false := by
    change core.array.equality.SliceArray.ne core.cmp.PartialEqU8 m _ = _
    rw [Stub.differ]
    simp [ism,magic]
  have w8 := read32 s 8#usize c.owner a8
  have w12 := read32 s 12#usize c.symbol a12
  have w16 := read32 s 16#usize c.target a16
  have w38 := read32 s 38#usize (parts c.source).2.1 a38
  have b36 := byte 36#usize _ a36
  have b37 := byte 37#usize _ a37
  obtain ⟨p,pa,cutp,copyp,isp⟩ := range128 s 42#usize 58#usize (parts c.source).2.2 a42 rfl
  obtain ⟨q,qa,cutq,copyq,isq⟩ := range128 s 20#usize 36#usize c.fallback a20 rfl
  clear a0 a8 a12 a16 a20 a36 a37 a38 a42 byte
  obtain ⟨owner,symbol,target,fallback,open_,src⟩ := c
  rw [source.Candidate.decode]
  simp only [size,Bool.false_eq_true,ite_false,get,bind_ok,core.option.Try.branch,mark]
  cases open_ <;> cases src <;>
    simp only [flag,parts,ite_true,ite_false,Bool.false_eq_true] at b36 b37 w38 isp <;>
    simp [b36,b37,w38,cutp,copyp,isp,cutq,copyq,isq,w8,w12,w16,core.option.Try.branch,core.result.Result.ok,lift] <;> rfl

#print axioms restored

end WeakRecord
