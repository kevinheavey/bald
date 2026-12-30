import Coff
import LoopRounds
import LinkFields
import PeLinkReadProof

/-! Bald reads a record of an object's symbol table as the Lean linker does, in ordinary objects and in bigobj. -/
open Aeneas Aeneas.Std Result bald_coff bald_coff_index
open Stub (field unsigned)
open LinkBytes (bytes)
open Relr.Elf (number)
namespace CoffRecords
set_option linter.unusedSimpArgs false

/-- `r` is the symbol table of the file. Its last byte is below 4 GiB. -/
structure Table (data : Slice Std.U8) (h : PeLink.Header) (r : symbols.Records) : Prop where
  width : h.width = if r.big then 20 else 18
  /-- Bald leaves out the start of an empty table. -/
  start : h.rows ≠ 0 → r.start.val = h.table
  count : r.count.val = h.rows
  bytes : r.bytes.val = field data.val h.table (h.rows*h.width)
  room : h.table + h.rows*h.width ≤ data.val.length
  low : h.table + h.rows*h.width < 2^32

/-- `s` has what the file says in this row. -/
structure Decoded (data : Slice Std.U8) (h : PeLink.Header) (place : Nat) (s : bald_coff_types.Symbol) : Prop where
  text : s.name_raw.val = field data.val (h.row place) 8
  place_ : s.at.val = h.row place
  value : s.value.val = number (bytes data.val) (h.row place+8) 4
  sect : s.section_number.val = PeLink.sectionNumber h (number (bytes data.val) (h.row place+12) (2+(h.width-18)))
  type : s.sym_type.val = number (bytes data.val) (h.row place+14+(h.width-18)) 2
  storage : s.storage_class.val = number (bytes data.val) (h.row place+16+(h.width-18)) 1
  aux : s.aux_count.val = number (bytes data.val) (h.row place+17+(h.width-18)) 1

/-! ### Bytes of a record -/

theorem byte {N : Std.Usize} {l : List Std.U8} {p : Nat} (a : Std.Array Std.U8 N) (is : a.val = field l p N.val) (k : Std.Usize)
    (lt : k.val < N.val) : ∃ x, Array.index_usize a k = ok x ∧ l[p+k.val]? = some x := by
  obtain ⟨x,run,is'⟩ := Straight.result (Array.index_usize_spec a k (by scalar_tac))
  refine ⟨x,run,?_⟩
  have : a.val[k.val]? = some x := by rw [is']; exact List.getElem?_eq_getElem _
  rw [is,field,List.getElem?_take,ite_eq_left lt,List.getElem?_drop] at this
  exact this

private theorem run4 {l : List Std.U8} {q : Nat} {a b c d : Std.U8} (h0 : l[q]? = some a) (h1 : l[q+1]? = some b) (h2 : l[q+2]? = some c)
    (h3 : l[q+3]? = some d) : field l q 4 = [a,b,c,d] := by
  apply List.ext_getElem?
  intro i
  rw [field,List.getElem?_take,List.getElem?_drop]
  rcases i with _ | _ | _ | _ | i <;> simp [h0,h1,h2,h3]

theorem number4 {l : List Std.U8} {q : Nat} {a b c d : Std.U8} (h0 : l[q]? = some a) (h1 : l[q+1]? = some b) (h2 : l[q+2]? = some c)
    (h3 : l[q+3]? = some d) : (core.num.U32.from_le_bytes (Array.make 4#usize [a,b,c,d])).val = number (bytes l) q 4 := by
  have : q+3 < l.length := (List.getElem?_eq_some_iff.mp h3).1
  rw [Stub.word32,LinkFields.number_unsigned l q 4 (by omega),run4 h0 h1 h2 h3]; rfl

theorem number2 {l : List Std.U8} {q : Nat} {a b : Std.U8} (h0 : l[q]? = some a) (h1 : l[q+1]? = some b) :
    (core.num.U16.from_le_bytes (Array.make 2#usize [a,b])).val = number (bytes l) q 2 := by
  have : q+1 < l.length := (List.getElem?_eq_some_iff.mp h1).1
  have e : field l q 2 = [a,b] := by
    apply List.ext_getElem?
    intro i
    rw [field,List.getElem?_take,List.getElem?_drop]
    rcases i with _ | _ | i <;> simp [h0,h1]
  rw [Stub.word16,LinkFields.number_unsigned l q 2 (by omega),e]; rfl

theorem number1 {l : List Std.U8} {q : Nat} {a : Std.U8} (h0 : l[q]? = some a) : a.val = number (bytes l) q 1 := by
  have : q < l.length := (List.getElem?_eq_some_iff.mp h0).1
  have e : field l q 1 = [a] := by
    apply List.ext_getElem?
    intro i
    rw [field,List.getElem?_take,List.getElem?_drop]
    rcases i with _ | i <;> simp [h0]
  rw [LinkFields.number_unsigned l q 1 (by omega),e]; simp [unsigned]

/-- A part that the file has room for. -/
theorem slice_at (d : Slice Std.U8) (off n : Std.Usize) (room : off.val+n.val ≤ d.val.length) :
    ∃ s, bald_binary_read.slice d off n = ok (some s) ∧ s.val = field d.val off.val n.val := by
  have top : d.val.length ≤ Std.Usize.max := d.property
  obtain ⟨z,sum,is⟩ : ∃ z : Std.Usize, Usize.checked_add off n = some z ∧ z.val = off.val+n.val := by
    have spec := Usize.checked_add_bv_spec off n
    cases e : Usize.checked_add off n with
    | none => rw [e] at spec; simp at spec; scalar_tac
    | some z => rw [e] at spec; simp at spec; exact ⟨z,rfl,spec.2.1⟩
  obtain ⟨s,cut,val⟩ := Stub.middle d off z (by omega) (by omega)
  refine ⟨s,?_,by rw [val,is]; simp [field]⟩
  unfold bald_binary_read.slice bald_binary_read.range_end
  have keep : z.val ≤ d.val.length := by omega
  simp [lift,sum,core.option.Option.filter,bald_binary_read.range_end.closure.Insts.CoreOpsFunctionFnOnceTupleShared2UsizeBool.call_once,keep,
    core.option.Try.branch,core.slice.index.Slice.index,cut]

/-- A record that the file has room for. -/
theorem record_at {N : Std.Usize} (d : Slice Std.U8) (off : Std.Usize) (room : off.val+N.val ≤ d.val.length) :
    ∃ r, bald_binary_read.FixedRecord.at N d off = ok (some r) ∧ r.bytes.val = field d.val off.val N.val := by
  obtain ⟨s,run,is⟩ := slice_at d off N room
  have len : s.len = N := by
    apply UScalar.eq_of_val_eq
    have : s.val.length = N.val := by rw [is,field,List.length_take,List.length_drop]; omega
    simpa using this
  refine ⟨⟨.from s.val (by scalar_tac)⟩,?_,by simpa using is⟩
  unfold bald_binary_read.FixedRecord.at bald_binary_read.FixedRecord.new
  simp [run,core.option.Try.branch,core.array.TryFromSharedArraySlice.try_from,len,core.result.Result.ok]

private theorem field_field (l : List Std.U8) (p N k n : Nat) (fits : k+n ≤ N) : field (field l p N) k n = field l (p+k) n := by
  simp only [field,List.drop_take,List.drop_drop,List.take_take]
  congr 1
  omega

private theorem small_section (x : Std.U16) : (UScalar.hcast .I32 x : Std.I32).val = x.val := by
  have : x.val < 65536 := x.bv.isLt
  simp only [UScalar.hcast_val_eq]
  rw [Int.bmod_eq_of_le] <;> simp
  omega

private theorem folded (x : Std.U16) : (core.convert.num.FromI32I16.from (UScalar.hcast .I16 x)).val = CoreLink.signed 2 x.val := by
  have low : x.val < 65536 := x.bv.isLt
  rw [core.convert.num.FromI32I16.from_val_eq,UScalar.hcast_val_eq]
  unfold CoreLink.signed
  show Int.bmod (x.val : Int) (2^16) = _
  rw [Int.bmod_def]
  split <;> split <;> omega

/-! ### Fields of a record -/

private theorem plus (k : Std.Usize) (n : Std.Usize) (small : k.val+n.val < 2^31) :
    ∃ m, k + n = ok m ∧ Std.Usize.wrapping_add k n = m ∧ m.val = k.val+n.val := Straight.plusSize k n (by scalar_tac)

variable {N : Std.Usize} {l : List Std.U8} {p : Nat} {r : bald_binary_read.FixedRecord N}

theorem u8_at (is : r.bytes.val = field l p N.val) (k : Std.Usize) (lt : k.val < N.val) :
    ∃ v, bald_binary_read.FixedRecord.u8 k r = ok v ∧ v.val = number (bytes l) (p+k.val) 1 := by
  obtain ⟨x,run,at_⟩ := byte r.bytes is k lt
  exact ⟨x,run,number1 at_⟩

theorem u16_at (is : r.bytes.val = field l p N.val) (k : Std.Usize) (lt : k.val+2 ≤ N.val) (small : N.val < 2^30) :
    ∃ v, bald_binary_read.FixedRecord.u16_le k r = ok v ∧ v.val = number (bytes l) (p+k.val) 2 := by
  obtain ⟨k1,e1,w1,v1⟩ := plus k 1#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
  simp only [UScalar.ofNatCore_val_eq] at v1
  obtain ⟨x0,r0,a0⟩ := byte r.bytes is k (by omega)
  obtain ⟨x1,r1,a1⟩ := byte r.bytes is k1 (by omega)
  refine ⟨_,by unfold bald_binary_read.FixedRecord.u16_le; simp only [r0,e1,w1,r1,lift,bind_ok,bind_tc_ok]; rfl,?_⟩
  exact number2 a0 (by rw [v1] at a1; exact a1)

theorem array4_at (is : r.bytes.val = field l p N.val) (k : Std.Usize) (lt : k.val+4 ≤ N.val) (small : N.val < 2^30) :
    ∃ v, bald_binary_read.FixedRecord.array4 k r = ok v ∧ (core.num.U32.from_le_bytes v).val = number (bytes l) (p+k.val) 4 := by
  obtain ⟨k1,e1,w1,v1⟩ := plus k 1#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
  obtain ⟨k2,e2,w2,v2⟩ := plus k 2#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
  obtain ⟨k3,e3,w3,v3⟩ := plus k 3#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
  simp only [UScalar.ofNatCore_val_eq] at v1 v2 v3
  obtain ⟨x0,r0,a0⟩ := byte r.bytes is k (by omega)
  obtain ⟨x1,r1,a1⟩ := byte r.bytes is k1 (by omega)
  obtain ⟨x2,r2,a2⟩ := byte r.bytes is k2 (by omega)
  obtain ⟨x3,r3,a3⟩ := byte r.bytes is k3 (by omega)
  refine ⟨_,by unfold bald_binary_read.FixedRecord.array4; simp only [r0,e1,w1,r1,e2,w2,r2,e3,w3,r3,lift,bind_ok,bind_tc_ok]; rfl,?_⟩
  exact number4 a0 (by rw [v1] at a1; exact a1) (by rw [v2] at a2; exact a2) (by rw [v3] at a3; exact a3)

theorem u32_at (is : r.bytes.val = field l p N.val) (k : Std.Usize) (lt : k.val+4 ≤ N.val) (small : N.val < 2^30) :
    ∃ v, bald_binary_read.FixedRecord.u32_le k r = ok v ∧ v.val = number (bytes l) (p+k.val) 4 := by
  obtain ⟨a,run,is⟩ := array4_at is k lt small
  exact ⟨_,by unfold bald_binary_read.FixedRecord.u32_le; simp only [run,bind_ok,bind_tc_ok],is⟩

/-- An ordinary record of 18 bytes. -/
theorem small_exact {l : List Std.U8} {p : Nat} {r : bald_binary_read.FixedRecord 18#usize} (is : r.bytes.val = field l p 18) (at_ : Std.U32) :
    ∃ s, bald_coff_types.SymbolRecord.decode r at_ = ok s ∧ s.name_raw.val = field l p 8 ∧ s.at = at_ ∧ s.value.val = number (bytes l) (p+8) 4 ∧
      s.section_number.val = (if number (bytes l) (p+12) 2 ≤ 0xfeff then (number (bytes l) (p+12) 2 : Int) else CoreLink.signed 2 (number (bytes l) (p+12) 2)) ∧
      s.sym_type.val = number (bytes l) (p+14) 2 ∧ s.storage_class.val = number (bytes l) (p+16) 1 ∧ s.aux_count.val = number (bytes l) (p+17) 1 := by
  have is : r.bytes.val = field l p (18#usize : Std.Usize).val := is
  obtain ⟨x0,r0,a0⟩ := byte r.bytes is 0#usize (by decide)
  obtain ⟨x1,r1,a1⟩ := byte r.bytes is 1#usize (by decide)
  obtain ⟨x2,r2,a2⟩ := byte r.bytes is 2#usize (by decide)
  obtain ⟨x3,r3,a3⟩ := byte r.bytes is 3#usize (by decide)
  obtain ⟨x4,r4,a4⟩ := byte r.bytes is 4#usize (by decide)
  obtain ⟨x5,r5,a5⟩ := byte r.bytes is 5#usize (by decide)
  obtain ⟨x6,r6,a6⟩ := byte r.bytes is 6#usize (by decide)
  obtain ⟨x7,r7,a7⟩ := byte r.bytes is 7#usize (by decide)
  obtain ⟨v,rv,vv⟩ := u32_at is 8#usize (by decide) (by decide)
  obtain ⟨n,rn,vn⟩ := u16_at is 12#usize (by decide) (by decide)
  obtain ⟨t,rt,vt⟩ := u16_at is 14#usize (by decide) (by decide)
  obtain ⟨c,rc,vc⟩ := u8_at is 16#usize (by decide)
  obtain ⟨x,rx,vx⟩ := u8_at is 17#usize (by decide)
  simp only [UScalar.ofNatCore_val_eq] at a0 a1 a2 a3 a4 a5 a6 a7 vv vn vt vc vx
  have text : [x0,x1,x2,x3,x4,x5,x6,x7] = field l p 8 := by
    apply List.ext_getElem?
    intro i
    rw [field,List.getElem?_take,List.getElem?_drop]
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp_all
  unfold bald_coff_types.SymbolRecord.decode bald_binary_read.FixedRecord.impl.bytes
  simp only [r0,r1,r2,r3,r4,r5,r6,r7,rv,rn,rt,rc,rx,bind_ok,bind_tc_ok,lift]
  by_cases low : n ≤ 65279#u16
  · have : n.val ≤ 65279 := low
    refine ⟨{ name_raw := Array.make 8#usize [x0,x1,x2,x3,x4,x5,x6,x7], «at» := at_, value := v, section_number := UScalar.hcast .I32 n, sym_type := t, storage_class := c, aux_count := x },
      by simp only [low,ite_true,show (0#u16 ≤ n) from by scalar_tac,I32.Insts.CoreConvertFromU16.from,bind_ok,bind_tc_ok],by rw [← text]; rfl,rfl,vv,?_,vt,vc,vx⟩
    rw [ite_eq_left (by rw [← vn]; omega),← vn]
    exact small_section n
  · have : ¬ n.val ≤ 65279 := low
    refine ⟨{ name_raw := Array.make 8#usize [x0,x1,x2,x3,x4,x5,x6,x7], «at» := at_, value := v, section_number := core.convert.num.FromI32I16.from (UScalar.hcast .I16 n), sym_type := t, storage_class := c, aux_count := x },
      by simp only [low,ite_true,ite_false,show (0#u16 ≤ n) from by scalar_tac,bind_ok,bind_tc_ok],by rw [← text]; rfl,rfl,vv,?_,vt,vc,vx⟩
    rw [ite_eq_right (by rw [← vn]; omega),← vn]
    exact folded n

/-- A number of four bytes in a record of bigobj. -/
theorem word_at {l : List Std.U8} {p : Nat} (a : Std.Array Std.U8 20#usize) (is : a.val = field l p 20) (k : Std.Usize) (lt : k.val+4 ≤ 20) :
    ∃ v, symbols.Records.decode.closure.Insts.CoreOpsFunctionFnTupleUsizeU32.call a k = ok v ∧ v.val = number (bytes l) (p+k.val) 4 := by
  obtain ⟨v,run,is⟩ := array4_at (r := ⟨a⟩) (l := l) (p := p) is k lt (by decide)
  refine ⟨_,?_,is⟩
  have : symbols.Records.decode.closure.Insts.CoreOpsFunctionFnTupleUsizeU32.call a k =
      (do let v ← bald_binary_read.FixedRecord.array4 k ⟨a⟩; ok (core.num.U32.from_le_bytes v)) := by
    unfold symbols.Records.decode.closure.Insts.CoreOpsFunctionFnTupleUsizeU32.call bald_binary_read.FixedRecord.array4
    simp
  rw [this,run]; simp

private theorem folded4 (x : Std.U32) : (UScalar.hcast .I32 x : Std.I32).val = CoreLink.signed 4 x.val := by
  have low : x.val < 4294967296 := x.bv.isLt
  rw [UScalar.hcast_val_eq]
  unfold CoreLink.signed
  show Int.bmod (x.val : Int) (2^32) = _
  rw [Int.bmod_def]
  split <;> split <;> omega

theorem decode_exact {data : Slice Std.U8} {h : PeLink.Header} {r : symbols.Records} (t : Table data h r) (i : Std.Usize) (lt : i.val < h.rows) :
    ∃ s, symbols.Records.decode r i = ok s ∧ Decoded data h i.val s := by
  have top : r.bytes.val.length ≤ Std.Usize.max := r.bytes.property
  have whole : r.bytes.val.length = h.rows*h.width := by rw [t.bytes,field,List.length_take,List.length_drop]; have := t.room; omega
  have inside : i.val*h.width+h.width ≤ h.rows*h.width := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ lt
  have low := t.low
  have room := t.room
  have start := t.start (by omega)
  unfold symbols.Records.decode
  cases big : r.big with
  | false =>
    have w : h.width = 18 := by rw [t.width,big]; rfl
    rw [w] at inside whole room low
    obtain ⟨a,mul,mul',av⟩ := Straight.timesSize i 18#usize (by scalar_tac)
    simp only [UScalar.ofNatCore_val_eq] at av
    obtain ⟨rec,found,rb⟩ := record_at (N := 18#usize) r.bytes a (by simp only [UScalar.ofNatCore_val_eq]; omega)
    have cast : (UScalar.cast .U32 a : Std.U32).val = i.val*18 := by
      rw [UScalar.cast_val_eq,av]; exact Nat.mod_eq_of_lt (by have : UScalarTy.U32.numBits = 32 := rfl; rw [this]; omega)
    obtain ⟨at_,add,add',atv⟩ := Straight.plus32 r.start (UScalar.cast .U32 a) (by rw [cast,start]; scalar_tac)
    rw [start,cast] at atv
    have rb : rec.bytes.val = field data.val (h.row i.val) 18 := by
      rw [rb,t.bytes,av,w]
      exact (field_field _ _ _ _ _ (by simp only [UScalar.ofNatCore_val_eq]; omega)).trans (by simp [PeLink.Header.row,w])
    obtain ⟨s,dec,text,place_,value,sect,type,storage,aux⟩ := small_exact rb at_
    refine ⟨s,by simp only [Bool.false_eq_true,ite_false,mul,mul',add',bind_ok,bind_tc_ok,found,core.option.Option.expect,ofOption,lift,add,dec],
      text,by rw [place_,atv,PeLink.Header.row,w],value,?_,by rw [w]; exact type,by rw [w]; exact storage,by rw [w]; exact aux⟩
    rw [sect,PeLink.sectionNumber,w]
    simp
  | true =>
    have w : h.width = 20 := by rw [t.width,big]; rfl
    rw [w] at inside whole room low
    obtain ⟨a,mul,mul',av⟩ := Straight.timesSize i 20#usize (by scalar_tac)
    simp only [UScalar.ofNatCore_val_eq] at av
    obtain ⟨z,stop,stop',zv⟩ := Straight.plusSize a 20#usize (by scalar_tac)
    simp only [UScalar.ofNatCore_val_eq] at zv
    obtain ⟨cut,cutr,cutv⟩ := Stub.middle r.bytes a z (by omega) (by omega)
    have cutv : cut.val = field data.val (h.row i.val) 20 := by
      rw [cutv,show z.val-a.val = 20 by omega,t.bytes,av,w]
      exact (field_field _ _ _ _ _ (by omega)).trans (by simp [PeLink.Header.row,w])
    have row : h.row i.val+20 ≤ data.val.length := by rw [PeLink.Header.row,w]; omega
    have len : cut.len = 20#usize := by
      apply UScalar.eq_of_val_eq
      have : cut.val.length = 20 := by rw [cutv,field,List.length_take,List.length_drop]; omega
      simpa using this
    have arr : ∃ b : Std.Array Std.U8 20#usize, core.array.TryFromSharedArraySlice.try_from 20#usize cut = ok (.Ok b) ∧ b.val = cut.val := by
      refine ⟨.from cut.val (by scalar_tac),?_,by simp⟩
      simp [core.array.TryFromSharedArraySlice.try_from,len]
    obtain ⟨b,got,bv⟩ := arr
    have is : b.val = field data.val (h.row i.val) 20 := bv.trans cutv
    obtain ⟨n8,n8r,n8v⟩ := Stub.head b.to_slice 8#usize (by have := b.property; simp)
    obtain ⟨name_,nr,nv⟩ := Stub.array n8 (n := 8#usize) (by rw [n8v]; simp)
    have cast : (UScalar.cast .U32 a : Std.U32).val = i.val*20 := by
      rw [UScalar.cast_val_eq,av]; exact Nat.mod_eq_of_lt (by have : UScalarTy.U32.numBits = 32 := rfl; rw [this]; omega)
    obtain ⟨at_,add,add',atv⟩ := Straight.plus32 r.start (UScalar.cast .U32 a) (by rw [cast,start]; scalar_tac)
    rw [start,cast] at atv
    obtain ⟨v,rv,vv⟩ := word_at b is 8#usize (by decide)
    obtain ⟨n,rn,vn⟩ := word_at b is 12#usize (by decide)
    obtain ⟨x16,r16,a16⟩ := byte b is 16#usize (by decide)
    obtain ⟨x17,r17,a17⟩ := byte b is 17#usize (by decide)
    obtain ⟨x18,r18,a18⟩ := byte b is 18#usize (by decide)
    obtain ⟨x19,r19,a19⟩ := byte b is 19#usize (by decide)
    simp only [UScalar.ofNatCore_val_eq] at vv vn a16 a17 a18 a19
    refine ⟨{ name_raw := name_, «at» := at_, value := v, section_number := UScalar.hcast .I32 n,
              sym_type := core.num.U16.from_le_bytes (Array.make 2#usize [x16,x17]), storage_class := x18, aux_count := x19 },?_,
      ?_,by rw [atv,PeLink.Header.row,w],vv,?_,by rw [w]; exact number2 a16 a17,by rw [w]; exact number1 a18,by rw [w]; exact number1 a19⟩
    · simp only [ite_true,mul,mul',stop,stop',add',core.slice.index.Slice.index,cutr,got,core.array.Array.index,core.ops.index.IndexSlice,n8r,nr,core.result.Result.expect,
        lift,add,rv,rn,r16,r17,r18,r19,bind_ok,bind_tc_ok]
    · show name_.val = _
      rw [nv,n8v]
      have : b.to_slice.val = b.val := by simp
      rw [this,is]; simp [field,List.take_take]
    · rw [PeLink.sectionNumber,w]
      exact (folded4 n).trans (by rw [vn]; rfl)

/-! ### Auxiliary records -/

/-- Whether the record is marked as an auxiliary one. -/
def marked (s : Slice Std.U64) (k : Nat) : Bool := (s.val[k/64]?.getD 0#u64).val.testBit (k%64)

private theorem shl_ {t u} (x : UScalar t) (s : UScalar u) (h : s.val < t.numBits) : x <<< s = ok ⟨x.bv <<< s.val⟩ := by
  change UScalar.shiftLeft x s.val = _
  simp only [UScalar.shiftLeft,h,ite_true]
  rfl

private theorem shr_ {t u} (x : UScalar t) (s : UScalar u) (h : s.val < t.numBits) : x >>> s = ok ⟨x.bv >>> s.val⟩ := by
  change UScalar.shiftRight x s.val = _
  simp only [UScalar.shiftRight,h,ite_true]
  rfl

private theorem cast_small (i : Std.Usize) (h : i.val < 64) : (UScalar.cast .U32 i : Std.U32).val = i.val := by
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt (Nat.lt_trans h (by decide))

private theorem wrapped (i : Std.Usize) (h : i.val < 64) : Std.U64.wrapping_shl 1#u64 (UScalar.cast .U32 i) = ⟨1#64 <<< i.val⟩ := by
  rw [Straight.shlU64By _ _ (by rw [cast_small i h]; exact h),cast_small i h]
  rfl

private theorem wrapped_right (w : Std.U64) (i : Std.Usize) (h : i.val < 64) : Std.U64.wrapping_shr w (UScalar.cast .U32 i) = ⟨w.bv >>> i.val⟩ := by
  apply (UScalar.eq_equiv_bv_eq _ _).mpr
  change w.bv.ushiftRight ((UScalar.cast .U32 i : Std.U32).val % 64) = _
  rw [cast_small i h,Nat.mod_eq_of_lt h]
  rfl

private theorem mark_one (s : Slice Std.U64) (a : Std.Usize) (room : a.val < 64*s.val.length) :
    ∃ i i1 i2 i3 s', a % 64#usize = ok i ∧ (1#u64 <<< i : Result Std.U64) = ok i1 ∧ Std.U64.wrapping_shl 1#u64 (UScalar.cast .U32 i) = i1 ∧ a / 64#usize = ok i2 ∧ Slice.index_usize s i2 = ok i3 ∧
      Slice.update s i2 (i3 ||| i1) = ok s' ∧ s'.val.length = s.val.length ∧ ∀ k, marked s' k = (marked s k || decide (k = a.val)) := by
  obtain ⟨i,r1,v1⟩ := Straight.result (Std.Usize.rem_spec a (y := 64#usize) (by simp))
  obtain ⟨i2,r2,v2⟩ := Straight.result (Std.Usize.div_spec a (y := 64#usize) (by simp))
  simp only [UScalar.ofNatCore_val_eq] at v1 v2
  have small : i.val < 64 := by rw [v1]; omega
  have inside : i2.val < s.val.length := by rw [v2]; omega
  obtain ⟨i3,r3,v3⟩ := Straight.result (Slice.index_usize_spec s i2 (by scalar_tac))
  obtain ⟨s',r4,v4⟩ := Straight.result (Slice.update_spec s i2 (i3 ||| ⟨1#64 <<< i.val⟩) (by scalar_tac))
  refine ⟨i,⟨1#64 <<< i.val⟩,i2,i3,s',r1,shl_ _ _ small,wrapped i small,r2,r3,r4,by rw [v4]; simp,fun k => ?_⟩
  have old : s.val[i2.val]? = some i3 := by rw [v3]; exact List.getElem?_eq_getElem _
  have one : (1#64 <<< i.val).toNat = 2^i.val := by
    rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
    simpa using Nat.pow_lt_pow_right (by decide : 1 < 2) small
  have set : s'.val = s.val.set i2.val (i3 ||| ⟨1#64 <<< i.val⟩) := by rw [v4]; simp
  unfold marked
  rw [set,List.getElem?_set]
  by_cases here : i2.val = k/64
  · rw [ite_eq_left here,ite_eq_left (by omega),← here,old]
    show (i3.val ||| (1#64 <<< i.val).toNat).testBit (k%64) = _
    rw [Nat.testBit_or,one,Nat.testBit_two_pow]
    congr 1
    exact decide_eq_decide.mpr (by omega)
  · rw [ite_eq_right here,decide_eq_false (show ¬ k = a.val from fun e => here (by rw [e,v2])),Bool.or_false]

/-- **The marks of a range are set, and no other.** -/
theorem marks_exact (b : Std.Usize) : ∀ (n : Nat) (a : Std.Usize) (s : Slice Std.U64), b.val-a.val = n → b.val ≤ 64*s.val.length →
    ∃ s', symbols.Records.set_auxiliary_loop ⟨a,b⟩ s = ok s' ∧ s'.val.length = s.val.length ∧
      ∀ k, marked s' k = (marked s k || decide (a.val ≤ k ∧ k < b.val)) := by
  intro n
  induction n with
  | zero =>
    intro a s none_ _
    refine ⟨s,?_,rfl,fun k => by rw [decide_eq_false (by omega),Bool.or_false]⟩
    unfold symbols.Records.set_auxiliary_loop
    refine LoopRounds.last ?_
    simp only [symbols.Records.set_auxiliary_loop.body,LoopRounds.noNumber a b (by omega),bind_ok,bind_tc_ok,uncurry_apply_pair]
  | succ n ih =>
    intro a s left room
    obtain ⟨m,mv,next⟩ := LoopRounds.number a b (by omega)
    obtain ⟨i,i1,i2,i3,t,r1,r2,r2',r3,r4,r5,len,one⟩ := mark_one s a (by omega)
    obtain ⟨s',run,len',all⟩ := ih m t (by omega) (by omega)
    refine ⟨s',?_,len'.trans len,fun k => ?_⟩
    · unfold symbols.Records.set_auxiliary_loop at run ⊢
      refine (LoopRounds.more ?_).trans run
      simp only [symbols.Records.set_auxiliary_loop.body,next,r1,r2,r2',r3,r4,r5,lift,bind_ok,bind_tc_ok,uncurry_apply_pair]
    · rw [all,one,Bool.or_assoc]
      congr 1
      rw [← Bool.decide_or]
      exact decide_eq_decide.mpr (by omega)

/-- The record at a place is that of the file, or nothing if it is marked. -/
theorem at_exact (r : symbols.Records) (i : Std.Usize) (room : i.val < 64*r.auxiliary.val.length) :
    symbols.Records.at r i = if marked r.auxiliary i.val then bald_coff_types.Symbol.placeholder else symbols.Records.decode r i := by
  obtain ⟨m,r1,v1⟩ := Straight.result (Std.Usize.rem_spec i (y := 64#usize) (by simp))
  obtain ⟨d,r2,v2⟩ := Straight.result (Std.Usize.div_spec i (y := 64#usize) (by simp))
  simp only [UScalar.ofNatCore_val_eq] at v1 v2
  have small : m.val < 64 := by rw [v1]; omega
  obtain ⟨w,r3,v3⟩ := Straight.result (Slice.index_usize_spec r.auxiliary d (by scalar_tac))
  have old : r.auxiliary.val[i.val/64]? = some w := by rw [v3,← v2]; exact List.getElem?_eq_getElem _
  have bit : (((⟨w.bv >>> m.val⟩ : Std.U64) &&& 1#u64) != 0#u64) = marked r.auxiliary i.val := by
    unfold marked
    rw [old,← v1,Option.getD_some,Nat.testBit,Bool.eq_iff_iff,bne_iff_ne,bne_iff_ne]
    have val : ((⟨w.bv >>> m.val⟩ : Std.U64) &&& 1#u64).val = 1 &&& w.val >>> m.val := by
      rw [UScalar.val_and,Nat.and_comm]
      show 1 &&& (w.bv >>> m.val).toNat = _
      rw [BitVec.toNat_ushiftRight]; rfl
    rw [← val]
    exact not_congr ⟨fun e => by rw [e]; rfl,fun e => UScalar.eq_of_val_eq e⟩
  unfold symbols.Records.at
  simp only [r1,r2,r3,shr_ w m small,wrapped_right w m small,lift,bind_ok,bind_tc_ok,bit]

/-- The table that Bald makes of the file, before any mark. -/
private theorem new_same {data : Slice Std.U8} {h : PeLink.Header} (start count : Std.Usize) (big : Bool) (hs : start.val = h.table) (hc : count.val = h.rows)
    (width : h.width = if big then 20 else 18) (room : h.table + h.rows*h.width ≤ data.val.length) (low : h.table + h.rows*h.width < 2^32) :
    ∃ r, symbols.Records.new data start count big = ok (some r) ∧ Table data h r ∧ h.rows ≤ 64*r.auxiliary.val.length ∧
      ∀ k, marked r.auxiliary k = false := by
  have top : data.val.length ≤ Std.Usize.max := data.property
  let w : Std.Usize := if big then 20#usize else 18#usize
  have wv : w.val = h.width := by rw [width]; cases big <;> rfl
  have pos : h.rows ≤ h.rows*h.width := Nat.le_mul_of_pos_right _ (by rw [width]; cases big <;> decide)
  obtain ⟨size,mul,sv⟩ : ∃ z : Std.Usize, Usize.checked_mul count w = some z ∧ z.val = h.rows*h.width := by
    have spec := Usize.checked_mul_bv_spec count w
    cases e : Usize.checked_mul count w with
    | none => rw [e] at spec; simp at spec; rw [hc,wv] at spec; scalar_tac
    | some z => rw [e] at spec; simp at spec; exact ⟨z,rfl,by rw [spec.2.1,hc,wv]⟩
  obtain ⟨stop,sum,zv⟩ : ∃ z : Std.Usize, Usize.checked_add start size = some z ∧ z.val = h.table+h.rows*h.width := by
    have spec := Usize.checked_add_bv_spec start size
    cases e : Usize.checked_add start size with
    | none => rw [e] at spec; simp at spec; rw [hs,sv] at spec; scalar_tac
    | some z => rw [e] at spec; simp at spec; exact ⟨z,rfl,by rw [spec.2.1,hs,sv]⟩
  obtain ⟨words,div,dv⟩ : ∃ z : Std.Usize, core.num.Usize.div_ceil count 64#usize = ok z ∧ h.rows ≤ 64*z.val := by
    obtain ⟨z,run,least,_⟩ := Straight.result (UScalar.div_ceil.spec_bounds count (64#usize : Std.Usize) (by decide))
    simp only [UScalar.ofNatCore_val_eq] at least
    exact ⟨z,run,by omega⟩
  obtain ⟨v,fill,vv,vl⟩ := Straight.result (alloc.vec.from_elem_global_spec core.clone.CloneU64 0#u64 words rfl)
  have narrow (x : Std.Usize) (l : x.val < 2^32) : core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from x = ok (.Ok (UScalar.cast .U32 x)) ∧
      (UScalar.cast .U32 x : Std.U32).val = x.val := by
    constructor
    · simp only [core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from,core.num.tryFromUScalar]
      rw [ite_eq_left (show x.val ≤ UScalar.max .U32 by scalar_tac)]
    · rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt l
  obtain ⟨n1,c1⟩ := narrow start (by omega)
  obtain ⟨n2,c2⟩ := narrow count (by omega)
  have le : start.val ≤ stop.val ∧ stop.val ≤ data.val.length := by omega
  refine ⟨⟨.from (data.val.slice start.val stop.val) (by scalar_tac),UScalar.cast .U32 start,UScalar.cast .U32 count,big,v.slice⟩,?_,?_,?_,?_⟩
  · unfold symbols.Records.new
    have pick : (if big then ok 20#usize else ok 18#usize : Result Std.Usize) = ok w := by cases big <;> rfl
    have got : core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) data ⟨start,stop⟩ =
        ok (some (.from (data.val.slice start.val stop.val) (by scalar_tac))) := by
      simp only [core.slice.Slice.get,core.slice.index.SliceIndexRangeUsizeSlice.get]
      rw [ite_eq_left (show start ≤ stop ∧ stop ≤ data.length from le)]
    simp only [pick,lift,mul,sum,got,div,fill,n1,n2,core.option.Try.branch,core.result.Result.ok,bind_ok,bind_tc_ok,core.convert.IntoFrom.into,core.convert.FromBoxSliceVec,alloc.vec.FromBoxSliceVec.from]
  · refine ⟨width,fun _ => by rw [c1,hs],by rw [c2,hc],?_,room,low⟩
    simp [List.slice,field,hs,zv]
  · have : v.slice.val.length = words.val := vl
    show h.rows ≤ 64*v.slice.val.length
    omega
  · intro k
    unfold marked
    have : v.slice.val = List.replicate words.val 0#u64 := vv
    rw [this,List.getElem?_replicate]
    split <;> simp

theorem new_exact {data : Slice Std.U8} {h : PeLink.Header} (start count : Std.Usize) (big : Bool) (hs : start.val = if h.rows = 0 then 0 else h.table) (hc : count.val = h.rows)
    (width : h.width = if big then 20 else 18) (room : h.table + h.rows*h.width ≤ data.val.length) (low : h.table + h.rows*h.width < 2^32) :
    ∃ r, symbols.Records.new data start count big = ok (some r) ∧ Table data h r ∧ h.rows ≤ 64*r.auxiliary.val.length ∧
      ∀ k, marked r.auxiliary k = false := by
  by_cases none_ : h.rows = 0
  · rw [ite_eq_left none_] at hs
    obtain ⟨r,run,t,room',marks⟩ := new_same (data := data) (h := { h with table := 0 }) start count big hs hc width (by simp [none_]) (by simp [none_])
    exact ⟨r,run,⟨t.width,fun no => absurd none_ no,t.count,by rw [t.bytes]; simp [field,none_],room,low⟩,room',marks⟩
  · rw [ite_eq_right none_] at hs
    exact new_same start count big hs hc width room low

/-! ### The Lean linker's rows -/

/-- `s` is this row of the Lean linker. The name is still in the file: eight bytes here, or in the string table if four of them are zero. -/
structure Row (data : Slice Std.U8) (h : PeLink.Header) (row : PeLink.Row) (s : bald_coff_types.Symbol) : Prop where
  text : s.name_raw.val = field data.val (h.row row.place) 8
  place_ : s.at.val = h.row row.place
  value : s.value.val = row.value
  sect : s.section_number.val = row.sect
  type : s.sym_type.val = row.type
  storage : s.storage_class.val = row.storage
  aux : s.aux_count.val = row.aux

/-- **Bald and the Lean linker read the same row.** -/
theorem row_exact {data : Slice Std.U8} {h : PeLink.Header} {place : Nat} {row : PeLink.Row} {s : bald_coff_types.Symbol}
    (d : Decoded data h place s) (read : PeLink.rowAt (bytes data.val) h place = .ok row) : Row data h row s := by
  unfold PeLink.rowAt at read
  obtain ⟨_,_,read⟩ := CoreLink.bind_ok.mp read
  dsimp only at read
  have known : ∃ v n t c x, CoreLink.field (bytes data.val) (h.row place+8) 4 = .ok v ∧ CoreLink.field (bytes data.val) (h.row place+12) (2+(h.width-18)) = .ok n ∧
      CoreLink.field (bytes data.val) (h.row place+14+(h.width-18)) 2 = .ok t ∧ CoreLink.field (bytes data.val) (h.row place+16+(h.width-18)) 1 = .ok c ∧
      CoreLink.field (bytes data.val) (h.row place+17+(h.width-18)) 1 = .ok x ∧
      ∃ text, row = ⟨place,text,v,PeLink.sectionNumber h n,t,c,x⟩ := by
    split at read
    · obtain ⟨_,_,read⟩ := CoreLink.bind_ok.mp read
      obtain ⟨text,_,read⟩ := CoreLink.bind_ok.mp read
      obtain ⟨v,hv,read⟩ := CoreLink.bind_ok.mp read
      obtain ⟨n,hn,read⟩ := CoreLink.bind_ok.mp read
      obtain ⟨t,ht,read⟩ := CoreLink.bind_ok.mp read
      obtain ⟨c,hc,read⟩ := CoreLink.bind_ok.mp read
      obtain ⟨x,hx,read⟩ := CoreLink.bind_ok.mp read
      cases read
      exact ⟨v,n,t,c,x,hv,hn,ht,hc,hx,text,rfl⟩
    · obtain ⟨text,_,read⟩ := CoreLink.bind_ok.mp read
      obtain ⟨v,hv,read⟩ := CoreLink.bind_ok.mp read
      obtain ⟨n,hn,read⟩ := CoreLink.bind_ok.mp read
      obtain ⟨t,ht,read⟩ := CoreLink.bind_ok.mp read
      obtain ⟨c,hc,read⟩ := CoreLink.bind_ok.mp read
      obtain ⟨x,hx,read⟩ := CoreLink.bind_ok.mp read
      cases read
      exact ⟨v,n,t,c,x,hv,hn,ht,hc,hx,text,rfl⟩
  obtain ⟨v,n,t,c,x,hv,hn,ht,hc,hx,text,rfl⟩ := known
  exact ⟨d.text,d.place_,by rw [d.value,(PeLink.field_ok hv).2],by rw [d.sect,(PeLink.field_ok hn).2],by rw [d.type,(PeLink.field_ok ht).2],
    by rw [d.storage,(PeLink.field_ok hc).2],by rw [d.aux,(PeLink.field_ok hx).2]⟩

#print axioms row_exact
#print axioms marks_exact
#print axioms at_exact
#print axioms new_exact
#print axioms decode_exact
end CoffRecords
