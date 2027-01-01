import ElfReplaceEh
import RelativeWord

/-! The pointers of unwind records. A fixed-width field reads as a number, and a stored number reads back. -/
open Aeneas Aeneas.Std Result bald_elf_replace_eh
namespace EhField
open RelativeWord
set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false

/-- The width of a pointer in bytes and whether it is signed, by the low four bits of its encoding (DWARF's
`udata2`, `sdata2` and so on). The sign of an eight-byte pointer makes no difference to an address. -/
def form (encoding : Nat) : Option (Nat × Bool) :=
  match encoding % 16 with
  | 2 => some (2,false)
  | 10 => some (2,true)
  | 3 => some (4,false)
  | 11 => some (4,true)
  | 0 | 4 | 12 => some (8,true)
  | _ => none

/-- The value of a field in a section, if the section holds all of it. -/
def field (data : List Std.U8) (at_ encoding : Nat) : Option Int :=
  (form encoding).bind fun (n,signed) =>
    if at_ + n ≤ data.length then some (number signed ((data.drop at_).take n)) else none

theorem nibble (e : Std.U8) : (e &&& 15#u8).val = e.val % 16 := by
  change (e.bv &&& 15#8).toNat = _
  rw [BitVec.toNat_and,show (15#8).toNat = 2^4 - 1 from rfl,Nat.and_two_pow_sub_one_eq_mod]; rfl

theorem value16 (a : Array Std.U8 2#usize) : (UScalar.hcast .I16 (core.num.U16.from_le_bytes a) : Std.I16).val = number true a.val := by
  have len : a.val.length = 2 := a.property
  rw [number,ite_eq_left rfl,len,← Stub.word16]
  change (BitVec.setWidth 16 _).toInt = _
  rw [BitVec.toInt_eq_toNat_bmod,BitVec.toNat_setWidth,Nat.mod_eq_of_lt (show _ < 2^16 from (core.num.U16.from_le_bytes a).bv.isLt)]; rfl

theorem value32 (a : Array Std.U8 4#usize) : (UScalar.hcast .I32 (core.num.U32.from_le_bytes a) : Std.I32).val = number true a.val := by
  have len : a.val.length = 4 := a.property
  rw [number,ite_eq_left rfl,len,← Stub.word32]
  change (BitVec.setWidth 32 _).toInt = _
  rw [BitVec.toInt_eq_toNat_bmod,BitVec.toNat_setWidth,Nat.mod_eq_of_lt (show _ < 2^32 from (core.num.U32.from_le_bytes a).bv.isLt)]; rfl

theorem value64 (a : Array Std.U8 8#usize) : (UScalar.hcast .I64 (core.num.U64.from_le_bytes a) : Std.I64).val = number true a.val := by
  have len : a.val.length = 8 := a.property
  rw [number,ite_eq_left rfl,len,← Stub.word64]
  change (BitVec.setWidth 64 _).toInt = _
  rw [BitVec.toInt_eq_toNat_bmod,BitVec.toNat_setWidth,Nat.mod_eq_of_lt (show _ < 2^64 from (core.num.U64.from_le_bytes a).bv.isLt)]; rfl

/-- The bytes at an offset, as the three readers of `bald-elf-replace-elf` take them. -/
theorem taken (s : Slice Std.U8) (i n : Std.Usize) :
    (¬i.val + n.val ≤ s.val.length ∧ bald_binary_read.slice s i n = ok none) ∨
    (i.val + n.val ≤ s.val.length ∧ ∃ (r : Slice Std.U8) (a : Array Std.U8 n),
      bald_binary_read.slice s i n = ok (some r) ∧
      core.array.TryFromArrayCopySlice.try_from n core.marker.CopyU8 r = ok (.Ok a) ∧
      a.val = (s.val.drop i.val).take n.val) := by
  have mx := s.property
  have add := Std.Usize.checked_add_bv_spec i n
  cases h : Usize.checked_add i n with
  | none =>
    rw [h] at add
    simp at add
    refine .inl ⟨by omega,?_⟩
    simp [bald_binary_read.slice,bald_binary_read.range_end,lift,h,core.option.Option.filter,
      core.option.Try.branch,core.option.FromResidual.from_residual]
  | some j =>
    rw [h] at add
    have eq : j.val = i.val + n.val := add.2.1
    by_cases fit : i.val + n.val ≤ s.val.length
    · let r : Slice Std.U8 := .from ((s.val.drop i.val).take n.val) (by simp; omega)
      obtain ⟨a,made,is⟩ := Stub.array (n := n) r (by simp [r]; omega)
      refine .inr ⟨fit,r,a,?_,made,by simpa [r] using is⟩
      simp [bald_binary_read.slice,bald_binary_read.range_end,lift,h,core.option.Option.filter,
        bald_binary_read.range_end.closure.Insts.CoreOpsFunctionFnOnceTupleShared2UsizeBool.call_once,
        core.option.Try.branch,eq,fit,r,core.slice.index.Slice.index,
        core.slice.index.SliceIndexRangeUsizeSlice.index,List.slice]
    · refine .inl ⟨fit,?_⟩
      simp [bald_binary_read.slice,bald_binary_read.range_end,lift,h,core.option.Option.filter,
        bald_binary_read.range_end.closure.Insts.CoreOpsFunctionFnOnceTupleShared2UsizeBool.call_once,
        core.option.Try.branch,core.option.FromResidual.from_residual,eq,fit]

theorem at16 (s : Slice Std.U8) (i : Std.Usize) : ∃ o, bald_elf_replace_elf.u16_at s i = ok o ∧
    if i.val + 2 ≤ s.val.length then ∃ a : Array Std.U8 2#usize, o = some (core.num.U16.from_le_bytes a) ∧
      a.val = (s.val.drop i.val).take 2 else o = none := by
  rcases taken s i 2#usize with ⟨no,get⟩ | ⟨fit,r,a,get,made,is⟩
  · exact ⟨none,by simp [bald_elf_replace_elf.u16_at,bald_binary_read.read_u16_le,get,
      core.option.Try.branch,core.option.FromResidual.from_residual],by simpa using no⟩
  · exact ⟨some (core.num.U16.from_le_bytes a),by simp only [bald_elf_replace_elf.u16_at,
      bald_binary_read.read_u16_le,lift,get,made,bind_ok,core.option.Try.branch,core.result.Result.ok],
      by rw [ite_eq_left (by simpa using fit)]; exact ⟨a,rfl,is⟩⟩

theorem at32 (s : Slice Std.U8) (i : Std.Usize) : ∃ o, bald_elf_replace_elf.u32_at s i = ok o ∧
    if i.val + 4 ≤ s.val.length then ∃ a : Array Std.U8 4#usize, o = some (core.num.U32.from_le_bytes a) ∧
      a.val = (s.val.drop i.val).take 4 else o = none := by
  rcases taken s i 4#usize with ⟨no,get⟩ | ⟨fit,r,a,get,made,is⟩
  · exact ⟨none,by simp [bald_elf_replace_elf.u32_at,bald_binary_read.read_u32_le,get,
      core.option.Try.branch,core.option.FromResidual.from_residual],by simpa using no⟩
  · exact ⟨some (core.num.U32.from_le_bytes a),by simp only [bald_elf_replace_elf.u32_at,
      bald_binary_read.read_u32_le,lift,get,made,bind_ok,core.option.Try.branch,core.result.Result.ok],
      by rw [ite_eq_left (by simpa using fit)]; exact ⟨a,rfl,is⟩⟩

theorem at64 (s : Slice Std.U8) (i : Std.Usize) : ∃ o, bald_elf_replace_elf.u64_at s i = ok o ∧
    if i.val + 8 ≤ s.val.length then ∃ a : Array Std.U8 8#usize, o = some (core.num.U64.from_le_bytes a) ∧
      a.val = (s.val.drop i.val).take 8 else o = none := by
  rcases taken s i 8#usize with ⟨no,get⟩ | ⟨fit,r,a,get,made,is⟩
  · exact ⟨none,by simp [bald_elf_replace_elf.u64_at,bald_binary_read.read_u64_le,get,
      core.option.Try.branch,core.option.FromResidual.from_residual],by simpa using no⟩
  · exact ⟨some (core.num.U64.from_le_bytes a),by simp only [bald_elf_replace_elf.u64_at,
      bald_binary_read.read_u64_le,lift,get,made,bind_ok,core.option.Try.branch,core.result.Result.ok],
      by rw [ite_eq_left (by simpa using fit)]; exact ⟨a,rfl,is⟩⟩

theorem no_form {e k : Std.U8} (low : k.val = e.val % 16) (a : k = 2#uscalar → False) (b : k = 10#uscalar → False)
    (c : k = 3#uscalar → False) (d : k = 11#uscalar → False) (e' : k = 0#uscalar → False) (f : k = 4#uscalar → False)
    (g : k = 12#uscalar → False) : form e.val = none := by
  have no (n : Std.U8) (h : k = n → False) : e.val % 16 ≠ n.val := fun h' => h (UScalar.eq_of_val_eq (low.trans h'))
  have a : e.val % 16 ≠ 2 := no 2#u8 a
  have b : e.val % 16 ≠ 10 := no 10#u8 b
  have c : e.val % 16 ≠ 3 := no 3#u8 c
  have d : e.val % 16 ≠ 11 := no 11#u8 d
  have e' : e.val % 16 ≠ 0 := no 0#u8 e'
  have f : e.val % 16 ≠ 4 := no 4#u8 f
  have g : e.val % 16 ≠ 12 := no 12#u8 g
  unfold form
  split <;> first | contradiction | rfl

theorem wide16 (x : Std.U16) : (UScalar.hcast .I64 x : Std.I64).val = x.val := by
  have lt : x.bv.toNat < 2^16 := x.bv.isLt
  change (x.bv.setWidth 64).toInt = x.bv.toNat
  rw [BitVec.toInt_eq_toNat_of_lt (by rw [BitVec.toNat_setWidth]; omega),BitVec.toNat_setWidth,Nat.mod_eq_of_lt (by omega)]

theorem wide32 (x : Std.U32) : (core.convert.num.FromI64U32.from x).val = x.val := by
  simp [core.convert.num.FromI64U32.from]

theorem sign16 (x : Std.I16) : (core.convert.num.FromI64I16.from x).val = x.val :=
  BitVec.toInt_signExtend_of_le (x := x.bv) (v := 64) (by decide)

theorem sign32 (x : Std.I32) : (core.convert.num.FromI64I32.from x).val = x.val :=
  BitVec.toInt_signExtend_of_le (x := x.bv) (v := 64) (by decide)

-- One arm of `read`: the reader of the field's width, and what it does with the number.
local macro "arm " h:term:max ppSpace low:ident ppSpace k:num ppSpace f:term:max ppSpace v:term : tactic => `(tactic| (
  have here : _ % 16 = $k := Eq.symm $low
  obtain ⟨o,run,is⟩ := $h
  simp only [run,bind_ok,field,form,here,Option.bind_some]
  split at is <;> rename_i fit
  · obtain ⟨a,eq,b⟩ := is
    subst eq
    refine ⟨some ($f a),by simp [core.option.Try.branch,core.convert.num.FromI64U16.from,lift],?_⟩
    simp only [Option.map_some,fit,ite_true,← b]
    exact congrArg some ($v a)
  · subst is
    exact ⟨none,by simp [core.option.Try.branch,core.option.FromResidual.from_residual],by simp [fit]⟩))

/-- `read` gives the value of the field. -/
theorem read_ok (s : Slice Std.U8) (i : Std.Usize) (e : Std.U8) :
    ∃ o, bald_elf_replace_eh.read s i e = ok o ∧ o.map IScalar.val = field s.val i.val e.val := by
  have low := nibble e
  unfold bald_elf_replace_eh.read
  simp only [lift,bind_ok]
  generalize e &&& 15#u8 = k at low
  split
  · arm (at16 s i) low 2 (fun a => UScalar.hcast .I64 (core.num.U16.from_le_bytes a))
      fun a => (wide16 _).trans (congrArg _ (Stub.word16 a))
  · arm (at16 s i) low 10 (fun a => core.convert.num.FromI64I16.from (UScalar.hcast .I16 (core.num.U16.from_le_bytes a)))
      fun a => (sign16 _).trans (value16 a)
  · arm (at32 s i) low 3 (fun a => core.convert.num.FromI64U32.from (core.num.U32.from_le_bytes a))
      fun a => (wide32 _).trans (congrArg _ (Stub.word32 a))
  · arm (at32 s i) low 11 (fun a => core.convert.num.FromI64I32.from (UScalar.hcast .I32 (core.num.U32.from_le_bytes a)))
      fun a => (sign32 _).trans (value32 a)
  · arm (at64 s i) low 0 (fun a => UScalar.hcast .I64 (core.num.U64.from_le_bytes a)) fun a => value64 a
  · arm (at64 s i) low 4 (fun a => UScalar.hcast .I64 (core.num.U64.from_le_bytes a)) fun a => value64 a
  · arm (at64 s i) low 12 (fun a => UScalar.hcast .I64 (core.num.U64.from_le_bytes a)) fun a => value64 a
  · rename_i a b c d e' f g
    refine ⟨none,rfl,?_⟩
    have none_ := no_form low a b c d e' f g
    simp [field,none_]

/-- What storing a number does: nothing if the encoding has no fixed width, or the number or the field does not fit. -/
def Stored (data : List Std.U8) (at_ encoding : Nat) (v : Int) (out : List Std.U8) : Prop :=
  ∃ n signed bytes, form encoding = some (n,signed) ∧ Fits n signed v ∧ at_ + n ≤ data.length ∧ bytes.length = n ∧
    number signed bytes = v ∧ out = data.take at_ ++ bytes ++ data.drop (at_ + n)

theorem to16 (v : Std.I64) :
    (∃ x, U16.Insts.CoreConvertTryFromI64TryFromIntError.try_from v = ok (.Ok x) ∧ Fits 2 false v.val ∧
      (core.num.U16.to_le_bytes x).val.length = 2 ∧ number false (core.num.U16.to_le_bytes x).val = v.val) ∨
    (U16.Insts.CoreConvertTryFromI64TryFromIntError.try_from v = ok (.Err ()) ∧ ¬Fits 2 false v.val) := by
  by_cases h : 0 ≤ v.val ∧ v.val < 2^16
  · refine .inl ⟨_,dite_eq_left h,h,by simp,?_⟩
    rw [number,ite_eq_right (by decide),LeFields.value16]
    change ((v.val.toNat : Nat) : Int) = _
    omega
  · exact .inr ⟨dite_eq_right h,h⟩

theorem to32 (v : Std.I64) :
    (∃ x, core.convert.num.TryFromU32I64.try_from v = ok (.Ok x) ∧ Fits 4 false v.val ∧
      (core.num.U32.to_le_bytes x).val.length = 4 ∧ number false (core.num.U32.to_le_bytes x).val = v.val) ∨
    (core.convert.num.TryFromU32I64.try_from v = ok (.Err ()) ∧ ¬Fits 4 false v.val) := by
  by_cases h : 0 ≤ v.val ∧ v.val < 2^32
  · refine .inl ⟨_,dite_eq_left h,h,by simp,?_⟩
    rw [number,ite_eq_right (by decide),LeFields.value32]
    change ((v.val.toNat : Nat) : Int) = _
    omega
  · exact .inr ⟨dite_eq_right h,h⟩

theorem toI16 (v : Std.I64) :
    (∃ x, I16.Insts.CoreConvertTryFromI64TryFromIntError.try_from v = ok (.Ok x) ∧ Fits 2 true v.val ∧
      (core.num.I16.to_le_bytes x).val.length = 2 ∧ number true (core.num.I16.to_le_bytes x).val = v.val) ∨
    (I16.Insts.CoreConvertTryFromI64TryFromIntError.try_from v = ok (.Err ()) ∧ ¬Fits 2 true v.val) := by
  by_cases h : -2^15 ≤ v.val ∧ v.val < 2^15
  · obtain ⟨len,is⟩ := signed_bytes (n := 2) rfl (Std.I16.ofIntCore v.val h).bv (core.num.I16.to_le_bytes (.ofIntCore v.val h)).val
      (by simp [core.num.I16.to_le_bytes])
    exact .inl ⟨_,dite_eq_left h,h,len,is.trans (Std.I16.ofInt_val_eq h)⟩
  · exact .inr ⟨dite_eq_right h,h⟩

theorem to64 (v : Std.I64) : Fits 8 true v.val ∧ (core.num.I64.to_le_bytes v).val.length = 8 ∧
    number true (core.num.I64.to_le_bytes v).val = v.val := by
  have h := signed_bytes (n := 8) rfl v.bv (core.num.I64.to_le_bytes v).val (by simp [core.num.I64.to_le_bytes])
  exact ⟨⟨BitVec.le_toInt v.bv,BitVec.toInt_lt⟩,h.1,h.2⟩

/-- The bytes that a number leaves are determined. -/
theorem stored_one {data a b : List Std.U8} {i e : Nat} {v : Int} (ha : Stored data i e v a) (hb : Stored data i e v b) : a = b := by
  obtain ⟨n,s,x,f,_,_,l,is,rfl⟩ := ha
  obtain ⟨n',s',y,f',_,_,l',is',rfl⟩ := hb
  rw [f] at f'; cases f'
  rw [number_one (l.trans l'.symm) (is.trans is'.symm)]

def Outcome (s : Slice Std.U8) (at_ encoding : Nat) (v : Int) (r : core.result.Result Unit bald_failure.Failure × Slice Std.U8) : Prop :=
  (r.1 = .Ok () ∧ r.2.val.length = s.val.length ∧ Stored s.val at_ encoding v r.2.val) ∨
  ((∃ e, r.1 = .Err e) ∧ r.2 = s ∧
    ¬∃ n signed, form encoding = some (n,signed) ∧ Fits n signed v ∧ at_ + n ≤ s.val.length)

-- One arm of `store` for a width whose number might not fit, and one for eight bytes.
local macro "put " h:term:max ppSpace low:ident ppSpace k:num ppSpace w:num ppSpace sg:term:max ppSpace i:term:max ppSpace s:term:max ppSpace c:ident : tactic => `(tactic| (
  have here : _ % 16 = $k := Eq.symm $low
  have cases_ := $h
  rcases cases_ with ⟨x,run,fits,len,is⟩ | ⟨run,no⟩
  · simp only [run,bind_ok,core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch]
    by_cases room : $w ≤ ($s).val.length - ($i).val
    · have rest : $w + (($s).val.length - (($i).val + $w)) = ($s).val.length - ($i).val := by omega
      simp only [core.slice.Slice.first_chunk_mut,core.option.Option.ok_or_mut,core.result.Result.Insts.CoreOpsTry.branch_mut]
      simp [room,rest]
      refine .inl ⟨rfl,by simp; omega,$w,$sg,_,by simp [form,here],fits,by omega,len,is,?_⟩
      simp
    · simp [core.slice.Slice.first_chunk_mut,room,core.option.Option.ok_or_mut,core.result.Result.Insts.CoreOpsTry.branch_mut,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
      refine .inr ⟨⟨_,rfl⟩,by simp,?_⟩
      simp [form,here]; omega
  · simp [run,core.result.Result.map_err,$c:ident,core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
    exact .inr ⟨⟨_,rfl⟩,by simp,by simp [form,here,no]⟩))
local macro "whole " low:ident ppSpace k:num ppSpace v:term:max ppSpace i:term:max ppSpace s:term:max : tactic => `(tactic| (
  have here : _ % 16 = $k := Eq.symm $low
  obtain ⟨fits,len,is⟩ := to64 $v
  by_cases room : 8 ≤ ($s).val.length - ($i).val
  · have rest : 8 + (($s).val.length - (($i).val + 8)) = ($s).val.length - ($i).val := by omega
    simp only [core.slice.Slice.first_chunk_mut,core.option.Option.ok_or_mut,core.result.Result.Insts.CoreOpsTry.branch_mut]
    simp [room,rest]
    refine .inl ⟨rfl,by simp; omega,8,true,_,by simp [form,here],fits,by omega,len,is,?_⟩
    simp
  · simp [core.slice.Slice.first_chunk_mut,room,core.option.Option.ok_or_mut,core.result.Result.Insts.CoreOpsTry.branch_mut,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
    refine .inr ⟨⟨_,rfl⟩,by simp,?_⟩
    simp [form,here]; omega))

theorem store_ok (s : Slice Std.U8) (i : Std.Usize) (e : Std.U8) (v : Std.I64) :
    store s i e v ⦃ r => Outcome s i.val e.val v.val r ⦄ := by
  have low := nibble e
  unfold store
  simp only [core.slice.Slice.get_mut,core.slice.index.SliceIndexRangeFromUsizeSlice.get_mut]
  by_cases inside : i.val ≤ s.val.length
  · simp only [Slice.length,inside,ite_true]
    simp only [lift,bind_ok,core.option.Option.ok_or_mut,core.result.Result.Insts.CoreOpsTry.branch_mut]
    generalize e &&& 15#u8 = k at low
    split
    · put (to16 v) low 2 2 false i s store.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorFailure.call_once
    · put (toI16 v) low 10 2 true i s store.closure_1.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorFailure.call_once
    · put (to32 v) low 3 4 false i s store.closure_2.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorFailure.call_once
    · put (toI32 v) low 11 4 true i s store.closure_3.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorFailure.call_once
    · whole low 0 v i s
    · whole low 4 v i s
    · whole low 12 v i s
    · rename_i a b c d e' f g
      have none_ := no_form low a b c d e' f g
      have back : (Slice.drop s i).length = s.length - i.val := by simp
      simp
      exact .inr ⟨⟨_,rfl⟩,by simp,by simp [none_]⟩
  · have no (n : Nat) : ¬i.val + n ≤ s.val.length := by omega
    simp [Slice.length,inside,core.option.Option.ok_or_mut,core.result.Result.Insts.CoreOpsTry.branch_mut,lift,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
    exact .inr ⟨⟨_,rfl⟩,rfl,by simp [no]⟩

end EhField
