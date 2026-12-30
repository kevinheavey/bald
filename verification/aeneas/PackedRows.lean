import StubBytes
import SignedLeb
import AndroidRelocs

/-! Android's packed relocations hold every record, in order, as signed LEB128 differences. -/
open Aeneas Aeneas.Std Result bald_android_relocs
set_option linter.unusedSimpArgs false
namespace PackedRows
abbrev Bytes := List Std.U8

/-- Bytes in one word of a record, and in a record: address, symbol and type, and perhaps an addend. -/
def word (wide : Bool) : Nat := if wide then 8 else 4
def stride (wide rela : Bool) : Nat := word wide * if rela then 3 else 2

def address (wide : Bool) (r : Bytes) : Nat := Stub.unsigned (Stub.field r 0 (word wide))
def info (wide : Bool) (r : Bytes) : Nat := Stub.unsigned (Stub.field r (word wide) (word wide))
def addend (wide : Bool) (r : Bytes) : Int :=
  let u := Stub.unsigned (Stub.field r (2 * word wide) (word wide))
  if u < 2 ^ (8 * word wide - 1) then u else u - 2 ^ (8 * word wide)

/-- The first `k` records of `n` bytes. -/
def rows (n : Nat) : Nat → Bytes → List Bytes
  | 0,_ => []
  | k + 1,l => l.take n :: rows n k (l.drop n)

/-- As a signed 64-bit number. -/
def wrap (v : Int) : Int := v.bmod (2 ^ 64)

/-- What is written for each record after one with address `o` and addend `a`. -/
def deltas (wide rela : Bool) : Nat → Int → List Bytes → List Int
  | _,_,[] => []
  | o,a,r :: rs => wrap (address wide r - o) :: wrap (info wide r) ::
      if rela then wrap (addend wide r - a) :: deltas wide rela (address wide r) (addend wide r) rs
      else deltas wide rela (address wide r) a rs

/-- One group without shared fields holds all records. Flag 8 tells that they have addends. -/
def numbers (wide rela : Bool) (n : Nat) (raw : Bytes) : List Int :=
  [(n : Int),0,(n : Int),if rela then 8 else 0] ++ deltas wide rela 0 0 (rows (stride wide rela) n raw)

private theorem encoded_short (v : Std.I64) : (SignedLeb.encode v.val).length ≤ 10 := (SignedLeb.shortest v.val 9).mpr (by
  have := v.hBounds
  simp at this
  omega)

private theorem put (out : alloc.vec.Vec Std.U8) (v : Std.I64) (room : out.val.length + 10 ≤ Std.Usize.max) :
    ∃ r, bald_android_relocs.bald_binary_write.write_sleb128 out v = ok r ∧ r.val = out.val ++ SignedLeb.encode v.val ∧
      r.val.length ≤ out.val.length + 10 := by
  have short := encoded_short v
  obtain ⟨r,run,is⟩ := SignedLeb.write_sleb128_encodes out v (by omega)
  exact ⟨r,run,is,by rw [is,List.length_append]; omega⟩

private theorem load {T : Type} {n : Std.Usize} (inst : bald_binary_read.endian.Int T (Array Std.U8 n) core.array.TryFromSliceError)
    (value : T → Int) (meaning : Bytes → Int) (size : inst.SIZE = ok n)
    (convert : inst.coreconvertTryFromSelf_BytesSharedSliceU8Self_Clause4_ErrorInst.try_from =
      core.array.TryFromArrayCopySlice.try_from n core.marker.CopyU8)
    (decode : ∀ a, ∃ v, inst.from_bytes a .Little = ok v ∧ value v = meaning a.val)
    (r : Slice Std.U8) (k : Std.Usize) (fits : k.val + n.val ≤ r.val.length) :
    ∃ v, bald_binary_read.endian.ByteOrder.get_at.default (bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder false) inst r k = ok v ∧
      value v = meaning (Stub.field r.val k.val n.val) := by
  have top : r.val.length ≤ Std.Usize.max := r.property
  obtain ⟨m,add,wadd,is⟩ := Straight.plusSize k n (by omega)
  obtain ⟨s,cut,part⟩ := Stub.middle r k m (by omega) (by omega)
  have part : s.val = Stub.field r.val k.val n.val := by rw [part,is,Nat.add_sub_cancel_left]; rfl
  obtain ⟨a,copy,same⟩ := Stub.array (n := n) s (by rw [part,Stub.field,List.length_take,List.length_drop]; omega)
  obtain ⟨v,run,val⟩ := decode a
  refine ⟨v,?_,by rw [val,same,part]⟩
  unfold bald_binary_read.endian.ByteOrder.get_at.default
  simp only [size,lift,add,wadd,bind_ok,core.slice.index.Slice.index,cut,core.convert.TryInto.Blanket.try_into,convert,copy,
    bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder.ENDIAN,Bool.false_eq_true,ite_false,run]

private theorem load32 (r : Slice Std.U8) (k : Std.Usize) (fits : k.val + 4 ≤ r.val.length) : ∃ v,
    bald_binary_read.endian.ByteOrder.get_at.default (bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder false)
      U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError r k = ok v ∧
    (v.val : Int) = Stub.unsigned (Stub.field r.val k.val (4#usize : Std.Usize).val) :=
  load (n := 4#usize) U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError (fun v => (v.val : Int)) (fun l => (Stub.unsigned l : Int))
    (by simp only [U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError.SIZE]) rfl (fun a => ⟨_,rfl,congrArg Nat.cast (Stub.word32 a)⟩) r k fits

private theorem load64 (r : Slice Std.U8) (k : Std.Usize) (fits : k.val + 8 ≤ r.val.length) : ∃ v,
    bald_binary_read.endian.ByteOrder.get_at.default (bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder false)
      U64.Insts.Bald_binary_readEndianIntArrayU88TryFromSliceError r k = ok v ∧
    (v.val : Int) = Stub.unsigned (Stub.field r.val k.val (8#usize : Std.Usize).val) :=
  load (n := 8#usize) U64.Insts.Bald_binary_readEndianIntArrayU88TryFromSliceError (fun v => (v.val : Int)) (fun l => (Stub.unsigned l : Int))
    (by simp only [U64.Insts.Bald_binary_readEndianIntArrayU88TryFromSliceError.SIZE]) rfl (fun a => ⟨_,rfl,congrArg Nat.cast (Stub.word64 a)⟩) r k fits

private theorem loadI32 (r : Slice Std.U8) (k : Std.Usize) (fits : k.val + 4 ≤ r.val.length) : ∃ v,
    bald_binary_read.endian.ByteOrder.get_at.default (bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder false)
      I32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError r k = ok v ∧
    (v.val : Int) = Stub.signed (Stub.field r.val k.val (4#usize : Std.Usize).val) :=
  load (n := 4#usize) I32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError (fun v => v.val) Stub.signed
    (by simp only [I32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError.SIZE]) rfl (fun a => ⟨_,rfl,Stub.offset32 a⟩) r k fits

private theorem signed64 (a : Std.Array Std.U8 8#usize) : (core.num.I64.from_le_bytes a).val =
    if Stub.unsigned a.val < 2 ^ 63 then (Stub.unsigned a.val : Int) else Stub.unsigned a.val - 2 ^ 64 := by
  have cast_ {m n : Nat} (h : m = n) (x : BitVec m) : (x.cast h).toNat = x.toNat := by subst n; rfl
  change ((BitVec.fromLEBytes (a.val.map Std.U8.bv)).cast (by simp) : BitVec 64).toInt = _
  rw [BitVec.toInt_eq_toNat_cond,cast_,Stub.little]
  split_ifs <;> omega

private theorem loadI64 (r : Slice Std.U8) (k : Std.Usize) (fits : k.val + 8 ≤ r.val.length) : ∃ v,
    bald_binary_read.endian.ByteOrder.get_at.default (bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder false)
      I64.Insts.Bald_binary_readEndianIntArrayU88TryFromSliceError r k = ok v ∧
    (v.val : Int) = (fun l => if Stub.unsigned l < 2 ^ 63 then (Stub.unsigned l : Int) else Stub.unsigned l - 2 ^ 64)
      (Stub.field r.val k.val (8#usize : Std.Usize).val) :=
  load (n := 8#usize) I64.Insts.Bald_binary_readEndianIntArrayU88TryFromSliceError (fun v => v.val)
    (fun l => if Stub.unsigned l < 2 ^ 63 then (Stub.unsigned l : Int) else Stub.unsigned l - 2 ^ 64)
    (by simp only [I64.Insts.Bald_binary_readEndianIntArrayU88TryFromSliceError.SIZE]) rfl (fun a => ⟨_,rfl,signed64 a⟩) r k fits

private theorem stride_exact (wide rela : Bool) : ∃ n, Format.stride ⟨wide,rela⟩ = ok n ∧ n.val = stride wide rela := by
  obtain ⟨n0,m0,w0,v0⟩ := Straight.timesSize 8#usize 3#usize (by scalar_tac)
  obtain ⟨n1,m1,w1,v1⟩ := Straight.timesSize 8#usize 2#usize (by scalar_tac)
  obtain ⟨n2,m2,w2,v2⟩ := Straight.timesSize 4#usize 3#usize (by scalar_tac)
  obtain ⟨n3,m3,w3,v3⟩ := Straight.timesSize 4#usize 2#usize (by scalar_tac)
  unfold Format.stride
  cases wide <;> cases rela <;>
    simp only [Bool.false_eq_true,ite_true,ite_false,bind_ok,bind_tc_ok,lift,m0,w0,m1,w1,m2,w2,m3,w3]
  · exact ⟨n3,rfl,by simpa [stride,word] using v3⟩
  · exact ⟨n2,rfl,by simpa [stride,word] using v2⟩
  · exact ⟨n1,rfl,by simpa [stride,word] using v1⟩
  · exact ⟨n0,rfl,by simpa [stride,word] using v0⟩

private theorem offset_exact (wide rela : Bool) (r : Slice Std.U8) (len : r.val.length = stride wide rela) :
    ∃ v, Format.offset ⟨wide,rela⟩ r = ok v ∧ v.val = address wide r.val := by
  have four : (4#usize : Std.Usize).val = 4 := by simp
  have eight : (8#usize : Std.Usize).val = 8 := by simp
  have zero : (0#usize : Std.Usize).val = 0 := by simp
  unfold Format.offset address
  cases wide
  · obtain ⟨v,run,is⟩ := load32 r 0#usize (by rw [len]; cases rela <;> simp [stride,word])
    exact ⟨core.convert.num.FromU64U32.from v,by simp only [run,Bool.false_eq_true,ite_false,bind_ok],by
      rw [core.convert.num.FromU64U32.from_val_eq]; rw [zero,four] at is; exact_mod_cast is⟩
  · obtain ⟨v,run,is⟩ := load64 r 0#usize (by rw [len]; cases rela <;> simp [stride,word])
    exact ⟨v,by simp only [run,ite_true],by rw [zero,eight] at is; exact_mod_cast is⟩

private theorem info_exact (wide rela : Bool) (r : Slice Std.U8) (len : r.val.length = stride wide rela) :
    ∃ v, Format.info ⟨wide,rela⟩ r = ok v ∧ v.val = info wide r.val := by
  have four : (4#usize : Std.Usize).val = 4 := by simp
  have eight : (8#usize : Std.Usize).val = 8 := by simp
  unfold Format.info info
  cases wide
  · obtain ⟨v,run,is⟩ := load32 r 4#usize (by rw [len]; cases rela <;> simp [stride,word])
    exact ⟨core.convert.num.FromU64U32.from v,by simp only [run,Bool.false_eq_true,ite_false,bind_ok],by
      rw [core.convert.num.FromU64U32.from_val_eq]; rw [four] at is; exact_mod_cast is⟩
  · obtain ⟨v,run,is⟩ := load64 r 8#usize (by rw [len]; cases rela <;> simp [stride,word])
    exact ⟨v,by simp only [run,ite_true],by rw [eight] at is; exact_mod_cast is⟩

private theorem addend_exact (wide rela : Bool) (r : Slice Std.U8) (len : r.val.length = stride wide rela) :
    ∃ o, Format.addend ⟨wide,rela⟩ r = ok o ∧ if rela then ∃ v, o = some v ∧ v.val = addend wide r.val else o = none := by
  have four : (4#usize : Std.Usize).val = 4 := by simp
  have eight : (8#usize : Std.Usize).val = 8 := by simp
  have sixteen : (16#usize : Std.Usize).val = 16 := by simp
  unfold Format.addend core.bool.Bool.then
  cases rela
  · exact ⟨none,by simp,rfl⟩
  simp only [ite_true,Format.addend.closure.Insts.CoreOpsFunctionFnOnceTupleI64.call_once,addend]
  cases wide
  · obtain ⟨v,run,is⟩ := loadI32 r 8#usize (by rw [len]; simp [stride,word])
    refine ⟨some (core.convert.num.FromI64I32.from v),by simp [run],_,rfl,?_⟩
    rw [core.convert.num.FromI64I32.from_val_eq]
    rw [eight,four] at is
    exact is
  · obtain ⟨v,run,is⟩ := loadI64 r 16#usize (by rw [len]; simp [stride,word])
    refine ⟨some v,by simp [run],_,rfl,?_⟩
    rw [eight,sixteen] at is
    exact is

private theorem toWrap (v : Std.U64) : (UScalar.hcast .I64 v : Std.I64).val = wrap v.val := by
  change (v.bv.setWidth 64).toInt = _
  rw [BitVec.setWidth_eq,BitVec.toInt_eq_toNat_bmod]
  rfl

private theorem step_address (v o : Std.U64) : (UScalar.hcast .I64 (core.num.U64.wrapping_sub v o) : Std.I64).val = wrap ((v.val : Int) - o.val) := by
  rw [toWrap]
  change (((v.bv - o.bv).toNat : Nat) : Int).bmod _ = _
  rw [← BitVec.toInt_eq_toNat_bmod,BitVec.toInt_sub,BitVec.toInt_eq_toNat_bmod,BitVec.toInt_eq_toNat_bmod]
  simp [wrap]

private theorem step_addend (v o : Std.I64) : (core.num.I64.wrapping_sub v o).val = wrap (v.val - o.val) := by
  change (v.bv - o.bv).toInt = _
  rw [BitVec.toInt_sub]
  rfl

private theorem chunks (n : Nat) (pos : 0 < n) : ∀ (k : Nat) (l : Bytes), l.length = k * n → (List.toChunksExact n pos l).1 = rows n k l
  | 0,l,h => by
    unfold List.toChunksExact
    rw [dite_eq_left (by omega)]
    rfl
  | k + 1,l,h => by
    rw [Nat.add_mul,Nat.one_mul] at h
    unfold List.toChunksExact
    rw [dite_eq_right (by omega)]
    simp only [rows]
    rw [chunks n pos k (l.drop n) (by rw [List.length_drop]; omega)]

private theorem rows_length (n : Nat) : ∀ (k : Nat) (l : Bytes), l.length = k * n → ∀ r ∈ rows n k l, r.length = n
  | 0,_,_,r,h => by simp [rows] at h
  | k + 1,l,len,r,h => by
    rw [Nat.add_mul,Nat.one_mul] at len
    simp only [rows,List.mem_cons] at h
    rcases h with rfl | h
    · rw [List.length_take]; omega
    · exact rows_length n k (l.drop n) (by rw [List.length_drop]; omega) r h

private theorem rows_count (n : Nat) : ∀ (k : Nat) (l : Bytes), (rows n k l).length = k
  | 0,_ => rfl
  | k + 1,l => by rw [rows,List.length_cons,rows_count n k]

private theorem again {α β : Type} {body : α → Result (ControlFlow α β)} {x y : α} (h : body x = ok (.cont y)) : loop body x = loop body y := by
  rw [loop.eq_def,h]
  simp only [bind_ok]

private theorem walk (wide rela : Bool) (left : Slice Std.U8) : ∀ (rs : List (Slice Std.U8)) (out : alloc.vec.Vec Std.U8) (o : Std.U64) (a : Std.I64),
    (∀ r ∈ rs, r.val.length = stride wide rela) → out.val.length + 30 * rs.length ≤ Std.Usize.max →
    ∃ all, fields_loop ⟨rs,left⟩ wide rela out o a = ok all ∧
      all.val = out.val ++ (deltas wide rela o.val a.val (rs.map (·.val))).flatMap SignedLeb.encode := by
  intro rs
  induction rs with
  | nil =>
    intro out o a _ _
    refine ⟨out,?_,by simp [deltas]⟩
    rw [fields_loop,loop.eq_def]
    simp [fields_loop.body,core.slice.iter.IteratorChunksExact.next]
  | cons r rs ih =>
    intro out o a len room
    simp only [List.length_cons] at room
    have here := len r (by simp)
    obtain ⟨v,off,isv⟩ := offset_exact wide rela r here
    obtain ⟨i,inf,isi⟩ := info_exact wide rela r here
    obtain ⟨d,add,isd⟩ := addend_exact wide rela r here
    obtain ⟨o1,put1,is1,le1⟩ := put out (UScalar.hcast .I64 (core.num.U64.wrapping_sub v o)) (by omega)
    obtain ⟨o2,put2,is2,le2⟩ := put o1 (UScalar.hcast .I64 i) (by omega)
    unfold fields_loop at ih ⊢
    cases rela with
    | false =>
      obtain rfl : d = none := isd
      obtain ⟨all,run,is⟩ := ih o2 v a (fun q h => len q (by simp [h])) (by omega)
      refine ⟨all,(again (by
        simp only [fields_loop.body,core.slice.iter.IteratorChunksExact.next,uncurry,bind_ok,off,lift,put1,inf,put2,add])).trans run,?_⟩
      rw [is,is2,is1,step_address,toWrap,isv,isi]
      simp [deltas]
    | true =>
      obtain ⟨w,rfl,isw⟩ := isd
      obtain ⟨o3,put3,is3,le3⟩ := put o2 (core.num.I64.wrapping_sub w a) (by omega)
      obtain ⟨all,run,is⟩ := ih o3 v w (fun q h => len q (by simp [h])) (by omega)
      refine ⟨all,(again (by
        simp only [fields_loop.body,core.slice.iter.IteratorChunksExact.next,uncurry,bind_ok,off,lift,put1,inf,put2,add,put3])).trans run,?_⟩
      rw [is,is3,is2,is1,step_address,toWrap,step_addend,isv,isi,isw]
      simp [deltas]

/-- A table of whole records becomes the magic number and the numbers above, for any count of records. -/
theorem encode_exact (raw : Slice Std.U8) (wide rela : Bool) (n : Nat) (whole : raw.val.length = n * stride wide rela)
    (room : 44 + 30 * n ≤ Std.Usize.max) :
    ∃ out, encode raw wide rela = ok (.Ok out) ∧
      out.val = [0x41#u8,0x50#u8,0x53#u8,0x32#u8] ++ (numbers wide rela n raw.val).flatMap SignedLeb.encode := by
  obtain ⟨size,find,iss⟩ := stride_exact wide rela
  have pos : 0 < stride wide rela := by cases wide <;> cases rela <;> simp [stride,word]
  have div : raw.val.length % size.val = 0 := by rw [iss,whole]; exact Nat.mul_mod_left ..
  obtain ⟨count,quot,isc⟩ := UScalar.div_spec (Slice.len raw) (y := size) (by omega)
  have isc : count.val = n := by
    rw [isc,iss]; simp only [Slice.len_val,Slice.length]; rw [whole,Nat.mul_div_cancel _ pos]
  have small : n < 2 ^ 62 := by
    have : Std.Usize.max < 2 ^ 64 := by
      have := System.Platform.numBits_eq
      have : 2 ^ System.Platform.numBits ≤ 2 ^ 64 := by rcases this with e | e <;> simp [e]
      have : 0 < 2 ^ System.Platform.numBits := Nat.pow_pos (by decide)
      have : Std.Usize.max = 2 ^ System.Platform.numBits - 1 := by simp [Usize.max,Usize.numBits]
      omega
    omega
  have number : (UScalar.hcast .I64 count : Std.I64).val = n := by
    have same : (count.bv.setWidth 64).toNat = n := by
      rw [BitVec.toNat_setWidth]
      change count.val % 2 ^ 64 = n
      rw [isc]
      exact Nat.mod_eq_of_lt (by omega)
    change (count.bv.setWidth 64).toInt = n
    rw [BitVec.toInt_eq_toNat_of_lt (by omega),same]
  have flag : (8#i64 : Std.I64).val = 8 := by decide
  have empty : (0#i64 : Std.I64).val = 0 := by decide
  obtain ⟨out,push,iso⟩ := Straight.result (alloc.vec.Vec.extend_from_slice_spec core.clone.CloneU8 (alloc.vec.Vec.with_capacity Std.U8 (Slice.len raw))
    (Array.make 4#usize [65#u8,80#u8,83#u8,50#u8]).to_slice (fun _ _ => rfl) (by simp [alloc.vec.Vec.with_capacity]; omega))
  have iso : out.val = [65#u8,80#u8,83#u8,50#u8] := by rw [iso]; simp [alloc.vec.Vec.with_capacity,Array.to_slice]
  have four : out.val.length = 4 := by rw [iso]; rfl
  obtain ⟨o1,put1,is1,le1⟩ := put out (UScalar.hcast .I64 count) (by omega)
  obtain ⟨o2,put2,is2,le2⟩ := put o1 0#i64 (by omega)
  obtain ⟨o3,put3,is3,le3⟩ := put o2 (UScalar.hcast .I64 count) (by omega)
  obtain ⟨o4,put4,is4,le4⟩ := put o3 (if rela then 8#i64 else 0#i64) (by omega)
  obtain ⟨slices,left,cut,isl⟩ : ∃ slices left, core.slice.Slice.chunks_exact raw size = ok ⟨slices,left⟩ ∧
      slices.map (·.val) = rows (stride wide rela) n raw.val := by
    refine ⟨_,_,dite_eq_left (by omega),?_⟩
    rw [List.map_map]
    refine (List.map_congr_left (g := Subtype.val) (fun c _ => by simp)).trans ((List.attach_map_subtype_val _).trans ?_)
    simp only [iss]
    exact chunks _ pos n raw.val whole
  have each : ∀ r ∈ slices, r.val.length = stride wide rela := fun r h =>
    rows_length _ n raw.val whole _ (isl ▸ List.mem_map_of_mem h)
  have many : slices.length = n := by rw [← List.length_map (f := (·.val)),isl,rows_count]
  obtain ⟨all,run,is⟩ := walk wide rela left slices o4 0#u64 0#i64 each (by omega)
  have flagged : (if rela then ok 8#i64 else ok 0#i64 : Result Std.I64) = ok (if rela then 8#i64 else 0#i64) := by cases rela <;> rfl
  refine ⟨all,?_,?_⟩
  · unfold encode fields
    simp only [find,bind_ok,core.num.Usize.is_multiple_of,UScalar.is_multiple_of,Slice.len_val,Slice.length,div,BEq.rfl,anyhow.__private.not,
      Bool.Insts.Anyhow__privateNotBool.not,Bool.not_true,Bool.false_eq_true,ite_false,lift,push,quot,put1,put2,put3,flagged,put4,cut,run]
  · have zero : ((0#u64 : Std.U64).val : Nat) = 0 := by decide
    rw [is,is4,is3,is2,is1,iso,isl,number,empty,zero]
    cases rela <;> simp [numbers,flag,empty]

/-- A partial record is refused. -/
theorem partial_refused (raw : Slice Std.U8) (wide rela : Bool) (cut : ¬ stride wide rela ∣ raw.val.length) :
    encode raw wide rela = ok (.Err ()) := by
  obtain ⟨size,find,iss⟩ := stride_exact wide rela
  have rest : (raw.val.length % size.val == 0) = false := by
    rw [iss]; simpa [Nat.dvd_iff_mod_eq_zero] using cut
  unfold encode
  simp only [find,bind_ok,core.num.Usize.is_multiple_of,UScalar.is_multiple_of,Slice.len_val,Slice.length,rest,anyhow.__private.not,
    Bool.Insts.Anyhow__privateNotBool.not,Bool.not_false,ite_true,core.fmt.Arguments.from_str,anyhow.__private.format_err]
  exact Straight.pass rfl _

/-- Read one integer: every byte but its last has the top bit. -/
def one : Bytes → Option (Bytes × Bytes)
  | [] => none
  | b :: bs => if b.val < 128 then some ([b],bs) else (one bs).map fun (x,rest) => (b :: x,rest)

def ints : Nat → Bytes → Option (List Int × Bytes)
  | 0,l => some ([],l)
  | n + 1,l => (one l).bind fun (x,rest) => (ints n rest).map fun (xs,rest) => (SignedLeb.decode x :: xs,rest)

private theorem one_reads : ∀ (x rest : Bytes), x ≠ [] → SignedLeb.Continued x → one (x ++ rest) = some (x,rest)
  | [],_,h,_ => absurd rfl h
  | [b],rest,_,c => by
    have := c 0 (by simp)
    simp at this
    simp [one,this]
  | b :: b' :: bs,rest,_,c => by
    have top := c 0 (by simp)
    simp at top
    have tail : SignedLeb.Continued (b' :: bs) := fun i h => by
      have := c (i + 1) (by simpa using h)
      simpa using this
    have ih := one_reads (b' :: bs) rest (by simp) tail
    rw [List.cons_append,one,ite_eq_right (by omega),ih]
    rfl

/-- A reader of signed LEB128 integers gets back every number, and what follows them. -/
theorem values_read_back (rest : Bytes) : ∀ vs : List Int, ints vs.length (vs.flatMap SignedLeb.encode ++ rest) = some (vs,rest)
  | [] => rfl
  | v :: vs => by
    have full : SignedLeb.encode v ≠ [] := by
      intro h
      have := (SignedLeb.shortest v 0).not
      rw [SignedLeb.encode] at h
      split at h <;> simp at h
    rw [List.length_cons,ints,List.flatMap_cons,List.append_assoc,one_reads _ _ full (SignedLeb.continued v)]
    simp only [Option.bind_some,values_read_back rest vs,Option.map_some,SignedLeb.decoded]

/-- What a loader makes of the numbers: it adds each difference to the last address or addend. -/
def rebuild (wide rela : Bool) : Nat → Int → Nat → List Int → List (Nat × Nat × Int)
  | o,a,k + 1,d :: i :: more =>
    let here := ((o + d) % 2 ^ 64).toNat
    if rela then
      match more with
      | e :: more => (here,(i % 2 ^ 64).toNat,wrap (a + e)) :: rebuild wide rela here (wrap (a + e)) k more
      | [] => []
    else (here,(i % 2 ^ 64).toNat,0) :: rebuild wide rela here a k more
  | _,_,_,_ => []

private theorem unsigned_lt : ∀ l : Bytes, Stub.unsigned l < 256 ^ l.length
  | [] => by simp [Stub.unsigned]
  | b :: bs => by
    have := unsigned_lt bs
    have small : b.val < 256 := b.bv.isLt
    rw [Stub.unsigned,List.length_cons,Nat.pow_succ]
    omega

private theorem field_small (wide : Bool) (r : Bytes) (k : Nat) : Stub.unsigned (Stub.field r k (word wide)) < 2 ^ (8 * word wide) := by
  refine Nat.lt_of_lt_of_le (unsigned_lt _) ?_
  rw [show 256 = 2 ^ 8 from rfl,← Nat.pow_mul]
  refine Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ ?_)
  rw [Stub.field,List.length_take]
  exact Nat.min_le_left _ _

private theorem add_wrap (o v : Int) : ((o + wrap (v - o)) % 2 ^ 64) = v % 2 ^ 64 := by
  unfold wrap
  rw [Int.bmod_def]
  split <;> omega

/-- The loader finds each record's address, symbol, type and addend. -/
theorem rows_read_back (wide rela : Bool) : ∀ (rs : List Bytes) (o : Nat) (a : Int), 
    rebuild wide rela o a rs.length (deltas wide rela o a rs) =
      rs.map fun r => (address wide r,info wide r,if rela then addend wide r else 0) := by
  intro rs
  induction rs with
  | nil => intro o a; simp [rebuild]
  | cons r rs ih =>
    intro o a
    have wide_ : 2 ^ (8 * word wide) ≤ 2 ^ 64 := by cases wide <;> decide
    have s1 : address wide r < 2 ^ 64 := Nat.lt_of_lt_of_le (field_small wide r 0) wide_
    have s2 : info wide r < 2 ^ 64 := Nat.lt_of_lt_of_le (field_small wide r _) wide_
    have here : (((o : Int) + wrap (address wide r - o)) % 2 ^ 64).toNat = address wide r := by rw [add_wrap]; omega
    have sym : (wrap (info wide r) % 2 ^ 64).toNat = info wide r := by
      have := add_wrap 0 (info wide r)
      simp only [Int.zero_add,Int.sub_zero] at this
      omega
    have s3 : -2 ^ 63 ≤ addend wide r ∧ addend wide r < 2 ^ 63 := by
      have := field_small wide r (2 * word wide)
      unfold addend
      cases wide <;> simp only [word,Bool.false_eq_true,ite_false,ite_true] at this ⊢ <;> split <;> omega
    have sum : wrap (a + wrap (addend wide r - a)) = addend wide r := by
      have := add_wrap a (addend wide r)
      unfold wrap at this ⊢
      rw [Int.bmod_def]
      split <;> omega
    cases rela
    · simp only [deltas,Bool.false_eq_true,ite_false,List.length_cons,rebuild,List.map_cons,here,sym]
      rw [ih]
      simp
    · simp only [deltas,ite_true,List.length_cons,rebuild,List.map_cons,here,sym,sum]
      rw [ih]
      simp

/-- One record of a 64-bit file: address 0x3000, type 8, addend 5. -/
def relative : Slice Std.U8 := .from ([0#u8,0x30#u8] ++ List.replicate 6 0#u8 ++ [8#u8] ++ List.replicate 7 0#u8 ++ [5#u8] ++ List.replicate 7 0#u8) (by simp; scalar_tac)

set_option maxRecDepth 4096 in
theorem relative_packed : ∃ out, encode relative true true = ok (.Ok out) ∧ out.val = [0x41#u8,0x50#u8,0x53#u8,0x32#u8] ++ (numbers true true 1 relative.val).flatMap SignedLeb.encode :=
  encode_exact relative true true 1 (by rw [relative,Slice.from_val]; decide) (by scalar_tac)

/-- The same record is one and a half of those without an addend. -/
theorem relative_partial : encode relative true false = ok (.Err ()) := partial_refused relative true false (by rw [relative,Slice.from_val]; decide)

#print axioms encode_exact
#print axioms partial_refused
#print axioms values_read_back
#print axioms rows_read_back

end PackedRows
