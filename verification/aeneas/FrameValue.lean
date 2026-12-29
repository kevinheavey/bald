import LinkFields
import MachoUnwindWrite
import MachoLinkRuntimeFrames

/-! The pointers in `__eh_frame` as the reference reads them, and the address that a relocated field names. -/
open Aeneas Aeneas.Std Result bald_macho_unwind_write bald_macho_unwind
open MachoLink.Runtime.Frames (width value)
namespace FrameValue
set_option linter.unusedSimpArgs false

/-- The `n` bytes at `k`, if they are all there. -/
theorem cut (d : Slice Std.U8) (k n : Std.Usize) :
    (d.val.length < k.val + n.val ∧ bald_binary_read.slice d k n = ok none) ∨
    (k.val + n.val ≤ d.val.length ∧ ∃ a : Std.Array Std.U8 n, a.val = Stub.field d.val k.val n.val ∧
      ∃ s, bald_binary_read.slice d k n = ok (some s) ∧
        core.array.TryFromArrayCopySlice.try_from n core.marker.CopyU8 s = ok (.Ok a)) := by
  have top : d.val.length ≤ Std.Usize.max := d.property
  have sum := Std.Usize.checked_add_bv_spec k n
  unfold bald_binary_read.slice bald_binary_read.range_end
  cases e : Std.Usize.checked_add k n with
  | none =>
    rw [e] at sum
    have : Std.Usize.max < k.val + n.val := sum
    exact .inl ⟨by omega,by simp [lift,e,core.option.Option.filter,core.option.Try.branch,core.option.FromResidual.from_residual]⟩
  | some m =>
    rw [e] at sum
    have is : m.val = k.val + n.val := sum.2.1
    by_cases fits : k.val + n.val ≤ d.val.length
    · obtain ⟨s,at_,part⟩ := Stub.middle d k m (by omega) (by omega)
      obtain ⟨a,copy,same⟩ := Stub.array (n := n) s (by rw [part,List.length_take,List.length_drop]; omega)
      refine .inr ⟨fits,a,by rw [same,part,Stub.field,is]; congr 1; omega,s,?_,copy⟩
      have : m.val ≤ d.val.length := by omega
      simp [lift,e,core.option.Option.filter,core.option.Try.branch,this,core.slice.index.Slice.index,
        bald_binary_read.range_end.closure.Insts.CoreOpsFunctionFnOnceTupleShared2UsizeBool.call_once,at_]
    · have : ¬ m.val ≤ d.val.length := by omega
      exact .inl ⟨by omega,by simp [lift,e,core.option.Option.filter,core.option.Try.branch,this,
        bald_binary_read.range_end.closure.Insts.CoreOpsFunctionFnOnceTupleShared2UsizeBool.call_once,
        core.option.FromResidual.from_residual]⟩

private theorem natCast {m n : Nat} (h : m = n) (x : BitVec m) : (x.cast h).toNat = x.toNat := by
  subst n; rfl

private theorem bits16 (a : Std.Array Std.U8 2#usize) : (core.num.I16.from_le_bytes a).bv.toNat = Stub.unsigned a.val := by
  change ((BitVec.fromLEBytes (a.val.map Std.U8.bv)).cast (by simp) : BitVec 16).toNat = _
  rw [natCast,Stub.little]

private theorem bits32 (a : Std.Array Std.U8 4#usize) : (core.num.I32.from_le_bytes a).bv.toNat = Stub.unsigned a.val := by
  change ((BitVec.fromLEBytes (a.val.map Std.U8.bv)).cast (by simp) : BitVec 32).toNat = _
  rw [natCast,Stub.little]

private theorem bits64 (a : Std.Array Std.U8 8#usize) : (core.num.I64.from_le_bytes a).bv.toNat = Stub.unsigned a.val := by
  change ((BitVec.fromLEBytes (a.val.map Std.U8.bv)).cast (by simp) : BitVec 64).toNat = _
  rw [natCast,Stub.little]

private theorem whole {t} (v : IScalar t) : v.val = if v.bv.toNat < 2 ^ (t.numBits-1) then (v.bv.toNat : Int) else v.bv.toNat - 2 ^ t.numBits := by
  change v.bv.toInt = _
  have pos : 0 < t.numBits := by cases t <;> simp
  have two : 2 ^ t.numBits = 2 * 2 ^ (t.numBits-1) := by rw [← Nat.pow_succ']; congr 1; omega
  rw [BitVec.toInt_eq_toNat_cond]
  push_cast
  split_ifs <;> first | rfl | omega

/-- The same bits without a sign. -/
private theorem pattern (v : Std.I64) : ((⟨v.bv⟩ : Std.U64).val : Int) = v.val % 2^64 := by
  change ((v.bv : BitVec 64).toNat : Int) = (v.bv : BitVec 64).toInt % 2^64
  have := (v.bv : BitVec 64).isLt
  rw [BitVec.toInt_eq_toNat_cond]
  split_ifs <;> omega

/-- What the reference adds to a stored number `n` bytes wide. -/
def extended (encoding n raw : Nat) : Nat :=
  if encoding%16 ≥ 8 && raw ≥ 2^(8*n-1) then raw+2^64-2^(8*n) else raw

private theorem low (e : Std.U8) : (e &&& 15#u8).val = e.val % 16 := by
  rw [UScalar.val_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 4

private theorem bound : ∀ l : List Std.U8, Stub.unsigned l < 256 ^ l.length
  | [] => by simp [Stub.unsigned]
  | b :: l => by
    have := bound l
    have : b.val < 256 := by scalar_tac
    simp only [Stub.unsigned,List.length_cons,Nat.pow_succ]; omega

/-- The number is there exactly when the reference finds a pointer of this format. -/
def Reads (d : Slice Std.U8) (k : Std.Usize) (e : Std.U8) (run : Result (Option Std.I64)) : Prop := ∃ r, run = ok r ∧
    match width (e.val%16) with
    | .error _ => r = none
    | .ok n => if k.val+n ≤ d.val.length then
        ∃ v, r = some v ∧ v.val % 2^64 = (extended e.val n (Stub.unsigned (Stub.field d.val k.val n)) : Int) % 2^64 else r = none

/-- A read of `n` bytes that extends their number as the format asks. -/
private theorem settle {d : Slice Std.U8} {k : Std.Usize} {e : Std.U8} (n : Std.Usize) (v : Std.Array Std.U8 n → Std.I64)
    (wide : width (e.val%16) = .ok n.val)
    (is : ∀ a, (v a).val % 2^64 = (extended e.val n.val (Stub.unsigned a.val) : Int) % 2^64) {run : Result (Option Std.I64)}
    (missing : bald_binary_read.slice d k n = ok none → run = ok none)
    (there : ∀ s a, bald_binary_read.slice d k n = ok (some s) →
      core.array.TryFromArrayCopySlice.try_from n core.marker.CopyU8 s = ok (.Ok a) → run = ok (some (v a))) :
    Reads d k e run := by
  unfold Reads
  rw [wide]
  simp only
  rcases cut d k n with ⟨short,got⟩ | ⟨fits,a,same,s,got,copy⟩
  · exact ⟨none,missing got,by rw [ite_eq_right (by omega)]⟩
  · refine ⟨_,there s a got copy,?_⟩
    rw [ite_eq_left fits,← same]
    exact ⟨_,rfl,is a⟩

private theorem few {n : Std.Usize} (a : Std.Array Std.U8 n) : Stub.unsigned a.val < 256 ^ n.val := by
  have := bound a.val; simpa using this

theorem number_read (d : Slice Std.U8) (k : Std.Usize) (e : Std.U8) : Reads d k e (read_number d k e) := by
  have small := low e
  unfold read_number
  simp only [lift,bind_ok]
  generalize e &&& 15#u8 = x at small
  have full (h : e.val % 16 = 0 ∨ e.val % 16 = 4 ∨ e.val % 16 = 12) : Reads d k e (bald_binary_read.read_i64_le d k) := by
    refine settle 8#usize core.num.I64.from_le_bytes (by rcases h with h | h | h <;> rw [h] <;> rfl) (fun a => ?_)
      (fun got => ?_) (fun s a got copy => ?_)
    · have w := whole (core.num.I64.from_le_bytes a)
      have := few a
      rw [bits64] at w
      rw [w]
      rcases h with h | h | h <;> simp only [extended,h] <;> simp at * <;> split_ifs <;> omega
    · simp [bald_binary_read.read_i64_le,got,core.option.Try.branch,core.option.FromResidual.from_residual]
    · simp [bald_binary_read.read_i64_le,got,core.option.Try.branch,copy,core.result.Result.ok,lift]
  split
  case h_1 => exact full (.inl small.symm)
  case h_2 => exact full (.inr (.inl small.symm))
  case h_3 => exact full (.inr (.inr small.symm))
  case h_4 =>
    have h : e.val % 16 = 3 := small.symm
    refine settle 4#usize (fun a => core.convert.num.FromI64U32.from (core.num.U32.from_le_bytes a)) (by rw [h]; rfl) (fun a => ?_)
      (fun got => ?_) (fun s a got copy => ?_)
    · have w := Stub.word32 a
      have : (core.convert.num.FromI64U32.from (core.num.U32.from_le_bytes a)).val = (core.num.U32.from_le_bytes a).val := by
        simp
      rw [this,w]
      simp [extended,h]
    · simp [bald_binary_read.read_u32_le,got,core.option.Try.branch,core.option.FromResidual.from_residual]
    · simp [bald_binary_read.read_u32_le,got,core.option.Try.branch,copy,core.result.Result.ok,lift]
  case h_5 =>
    have h : e.val % 16 = 11 := small.symm
    refine settle 4#usize (fun a => core.convert.num.FromI64I32.from (core.num.I32.from_le_bytes a)) (by rw [h]; rfl) (fun a => ?_)
      (fun got => ?_) (fun s a got copy => ?_)
    · have w := whole (core.num.I32.from_le_bytes a)
      have := few a
      have : (core.convert.num.FromI64I32.from (core.num.I32.from_le_bytes a)).val = (core.num.I32.from_le_bytes a).val := by
        exact BitVec.toInt_signExtend_of_le (by decide)
      rw [this,w,bits32]
      simp only [extended,h]
      simp at *
      split_ifs <;> omega
    · simp [bald_binary_read.read_i32_le,got,core.option.Try.branch,core.option.FromResidual.from_residual]
    · simp [bald_binary_read.read_i32_le,got,core.option.Try.branch,copy,core.result.Result.ok,lift]
  case h_6 =>
    have h : e.val % 16 = 2 := small.symm
    refine settle 2#usize (fun a => UScalar.hcast .I64 (core.num.U16.from_le_bytes a)) (by rw [h]; rfl) (fun a => ?_)
      (fun got => ?_) (fun s a got copy => ?_)
    · have w := Stub.word16 a
      have : (UScalar.hcast .I64 (core.num.U16.from_le_bytes a)).val = (core.num.U16.from_le_bytes a).val := by
        have := (core.num.U16.from_le_bytes a).hBounds
        rw [UScalarTy.U16_numBits_eq] at this
        simp only [UScalar.hcast_val_eq,IScalarTy.I64_numBits_eq]
        exact Int.bmod_eq_of_le (by omega) (by omega)
      rw [this,w]
      simp [extended,h]
    · simp [bald_binary_read.read_u16_le,got,core.option.Try.branch,core.option.FromResidual.from_residual]
    · simp [bald_binary_read.read_u16_le,got,core.option.Try.branch,copy,core.result.Result.ok,lift,core.convert.num.FromI64U16.from]
  case h_7 =>
    have h : e.val % 16 = 10 := small.symm
    refine settle 2#usize (fun a => core.convert.num.FromI64I16.from (core.num.I16.from_le_bytes a)) (by rw [h]; rfl) (fun a => ?_)
      (fun got => ?_) (fun s a got copy => ?_)
    · have w := whole (core.num.I16.from_le_bytes a)
      have := few a
      have : (core.convert.num.FromI64I16.from (core.num.I16.from_le_bytes a)).val = (core.num.I16.from_le_bytes a).val := by
        exact BitVec.toInt_signExtend_of_le (by decide)
      rw [this,w,bits16]
      simp only [extended,h]
      simp at *
      split_ifs <;> omega
    · simp [bald_binary_read.read_i16_le,got,core.option.Try.branch,core.option.FromResidual.from_residual]
    · simp [bald_binary_read.read_i16_le,got,core.option.Try.branch,copy,core.result.Result.ok,lift]
  case h_8 n0 n4 n12 n3 n11 n2 n10 =>
    have ne (y : Std.U8) (h : x ≠ y) : e.val % 16 ≠ y.val := fun q => h (UScalar.eq_of_val_eq (small.trans q))
    have : e.val % 16 ≠ 0 := ne 0#u8 n0
    have : e.val % 16 ≠ 4 := ne 4#u8 n4
    have : e.val % 16 ≠ 12 := ne 12#u8 n12
    have : e.val % 16 ≠ 3 := ne 3#u8 n3
    have : e.val % 16 ≠ 11 := ne 11#u8 n11
    have : e.val % 16 ≠ 2 := ne 2#u8 n2
    have : e.val % 16 ≠ 10 := ne 10#u8 n10
    have : ∃ why, width (e.val%16) = .error why := by unfold width; split <;> first | contradiction | exact ⟨_,rfl⟩
    obtain ⟨_,w⟩ := this
    exact ⟨none,rfl,by rw [w]⟩

/-- The size of a pointer is the one that the reference reads. -/
theorem size_read (e : Std.U8) : ∃ r, encoded_size e = ok r ∧ r.map (·.val) = (width (e.val%16)).toOption := by
  have small := low e
  unfold encoded_size
  simp only [lift,bind_ok]
  generalize e &&& 15#u8 = x at small
  split
  case h_8 n0 n4 n12 n2 n10 n3 n11 =>
    have ne (y : Std.U8) (h : x ≠ y) : e.val % 16 ≠ y.val := fun q => h (UScalar.eq_of_val_eq (small.trans q))
    have : e.val % 16 ≠ 0 := ne 0#u8 n0
    have : e.val % 16 ≠ 4 := ne 4#u8 n4
    have : e.val % 16 ≠ 12 := ne 12#u8 n12
    have : e.val % 16 ≠ 3 := ne 3#u8 n3
    have : e.val % 16 ≠ 11 := ne 11#u8 n11
    have : e.val % 16 ≠ 2 := ne 2#u8 n2
    have : e.val % 16 ≠ 10 := ne 10#u8 n10
    refine ⟨none,rfl,?_⟩
    unfold width
    split <;> first | contradiction | rfl
  all_goals exact ⟨_,rfl,by rw [← small]; rfl⟩

/-- A pointer's value is the one that the reference reads at the same place of a section loaded at `base`, and it is
missing exactly when the reference refuses it. -/
theorem value_read (d : Slice Std.U8) (k : Std.Usize) (e : Std.U8) (base : Std.U64) :
    ∃ r, read_encoded d k e base = ok r ∧
      r.map (·.val) = ((value (LinkBytes.bytes d.val) e.val k.val (base.val+k.val) d.val.length).toOption).map (·.1) := by
  obtain ⟨r,run,is⟩ := number_read d k e
  unfold read_encoded
  rw [run]
  have high : (e &&& 112#u8).val = 16 * (e.val/16%8) := by
    have : ∀ b : BitVec 8, (b &&& 112#8).toNat = 16 * (b.toNat/16%8) := by decide
    exact this e.bv
  cases w : width (e.val%16) with
  | error why =>
    rw [w] at is
    subst is
    exact ⟨none,by simp [core.option.Try.branch,core.option.FromResidual.from_residual],by simp [value,w,Bind.bind,Except.bind,Except.toOption]⟩
  | ok n =>
    rw [w] at is
    simp only at is
    by_cases fits : k.val+n ≤ d.val.length
    · rw [ite_eq_left fits] at is
      obtain ⟨v,rfl,is⟩ := is
      have number := LinkFields.number_unsigned d.val k.val n fits
      simp only [bind_ok,core.option.Try.branch,lift]
      generalize e &&& 112#u8 = x at high
      have same : value (LinkBytes.bytes d.val) e.val k.val (base.val+k.val) d.val.length =
          match e.val/16%8 with
          | 0 => .ok (extended e.val n (Stub.unsigned (Stub.field d.val k.val n))%2^64,k.val+n)
          | 1 => .ok ((extended e.val n (Stub.unsigned (Stub.field d.val k.val n))+(base.val+k.val))%2^64,k.val+n)
          | _ => .error "unsupported unwind pointer base" := by
        simp only [value,w,Bind.bind,Except.bind,CoreLink.require,fits,decide_true,ite_true,number,extended]
        rfl
      rw [same]
      generalize extended e.val n (Stub.unsigned (Stub.field d.val k.val n)) = raw at is ⊢
      split
      · have : e.val/16%8 = 0 := by have : 0 = 16*(e.val/16%8) := high; omega
        rw [this]
        refine ⟨some ⟨v.bv⟩,by simp only [core.num.I64.cast_unsigned,bind_ok],?_⟩
        simp only [Option.map_some,Except.toOption,Option.some.injEq]
        have := pattern v
        omega
      · have : e.val/16%8 = 1 := by have : 16 = 16*(e.val/16%8) := high; omega
        rw [this]
        refine ⟨_,rfl,?_⟩
        simp only [Option.map_some,Except.toOption,Option.some.injEq]
        have wraps := Stub.wraps (core.num.U64.wrapping_add base (UScalar.cast .U64 k)) v
        have place : (core.num.U64.wrapping_add base (UScalar.cast .U64 k)).val = (base.val+k.val) % 2^64 := by
          have small : k.val < 2^64 := by
            have fit := k.hBounds
            simp only [UScalarTy.Usize_numBits_eq] at fit
            rcases System.Platform.numBits_eq with w | w <;> rw [w] at fit <;> omega
          have := UScalar.wrapping_add_val_eq base (UScalar.cast .U64 k)
          have size : UScalar.size .U64 = 2 ^ 64 := by simp [UScalar.size_def]
          rw [UScalar.cast_val_eq,size,UScalarTy.U64_numBits_eq,Nat.mod_eq_of_lt small] at this
          exact this
        omega
      · rename_i n0 n1
        have ne (y : Std.U8) (h : x ≠ y) : 16 * (e.val/16%8) ≠ y.val := fun q => h (UScalar.eq_of_val_eq (high.trans q))
        have : 16 * (e.val/16%8) ≠ 0 := ne 0#u8 n0
        have : 16 * (e.val/16%8) ≠ 16 := ne 16#u8 n1
        refine ⟨none,rfl,?_⟩
        split <;> first | omega | rfl
    · rw [ite_eq_right fits] at is
      subst is
      exact ⟨none,by simp [core.option.Try.branch,core.option.FromResidual.from_residual],
        by simp [value,w,Bind.bind,Except.bind,Except.toOption,CoreLink.require,fits]⟩

/-- The placement is asked for exactly when the symbol is in a section and the field is there. Then the offset of the
address, modulo the address space, is given unless the address is below the base. Nothing else has an offset. -/
theorem symbol_placed {T : Type} (place : core.ops.function.FnOnce T Unit (Option (Std.U64 × Std.U64))) (f : T)
    (symbol : bald_macho_types.Nlist64) (d : Slice Std.U8) (k : Std.Usize) (base : Std.U64) :
    (symbol.n_type.val / 2 % 8 ≠ 7 ∨ d.val.length < k.val+8 → symbol_offset place symbol d k base f = ok none) ∧
    (symbol.n_type.val / 2 % 8 = 7 → k.val+8 ≤ d.val.length → ∃ after : Option (Std.U64 × Std.U64) → Option Std.U64,
      symbol_offset place symbol d k base f = (do let p ← place.call_once f (); ok (after p)) ∧ after none = none ∧
      ∀ out input : Std.U64, ∀ address : Nat, address < 2^64 →
        (address : Int) = (out.val + symbol.n_value.val + Stub.unsigned (Stub.field d.val k.val 8) - input.val : Int) % 2^64 →
        ∀ v : Std.U64, after (some (out,input)) = some v ↔ base.val + v.val = address) := by
  have kind : bald_macho_types.Nlist64.is_defined_sect symbol = ok (decide (symbol.n_type.val/2%8 = 7)) := by
    have : ∀ b : BitVec 8, b &&& 14#8 = 14#8 ↔ b.toNat/2%8 = 7 := by decide
    have := this symbol.n_type.bv
    simp only [bald_macho_types.Nlist64.is_defined_sect,bald_macho_types.Nlist64.n_type_field,bald_macho_types.N_TYPE,
      bald_macho_types.N_SECT,bind_ok,ok.injEq,decide_eq_decide,UScalar.eq_equiv_bv_eq]
    exact this
  unfold symbol_offset
  rw [kind]
  rcases cut d k 8#usize with ⟨short,got⟩ | ⟨fits,a,is,s,got,copy⟩
  · have short : d.val.length < k.val+8 := short
    have read : bald_binary_read.read_u64_le d k = ok none := by
      simp [bald_binary_read.read_u64_le,got,core.option.Try.branch,core.option.FromResidual.from_residual]
    refine ⟨fun _ => ?_,fun _ h => by omega⟩
    simp [read,core.option.Try.branch,core.option.FromResidual.from_residual]
  · have fits : k.val+8 ≤ d.val.length := fits
    have read : bald_binary_read.read_u64_le d k = ok (some (core.num.U64.from_le_bytes a)) := by
      simp [bald_binary_read.read_u64_le,got,core.option.Try.branch,copy,core.result.Result.ok,lift]
    refine ⟨fun h => by simp [show symbol.n_type.val/2%8 ≠ 7 by omega],fun h _ => ?_⟩
    let addend := core.num.U64.from_le_bytes a
    let address (p : Std.U64 × Std.U64) := core.num.U64.wrapping_add p.1
      (core.num.U64.wrapping_sub (core.num.U64.wrapping_add symbol.n_value addend) p.2)
    refine ⟨fun p => p.bind fun p => U64.checked_sub (address p) base,?_,rfl,?_⟩
    · simp only [h,decide_true,ite_true,bind_ok,read,core.option.Try.branch]
      congr 1
      funext p
      cases p with
      | none => simp [core.option.Try.branch,core.option.FromResidual.from_residual]
      | some p => obtain ⟨_,_⟩ := p; simp [core.option.Try.branch,lift,address,addend]
    · intro out input at_ small same v
      have size : UScalar.size .U64 = 2 ^ 64 := by simp [UScalar.size_def]
      have one := UScalar.wrapping_add_val_eq symbol.n_value addend
      have two := UScalar.wrapping_sub_val_eq (core.num.U64.wrapping_add symbol.n_value addend) input
      have three := UScalar.wrapping_add_val_eq out
        (core.num.U64.wrapping_sub (core.num.U64.wrapping_add symbol.n_value addend) input)
      have stored : addend.val = Stub.unsigned (Stub.field d.val k.val 8) := by rw [Stub.word64 a,is]; rfl
      rw [size] at one two three
      change (core.num.U64.wrapping_add symbol.n_value addend).val = _ at one
      change (core.num.U64.wrapping_sub (core.num.U64.wrapping_add symbol.n_value addend) input).val = _ at two
      change (address (out,input)).val = _ at three
      have fit : input.val < 2^64 := input.hBounds
      have : (address (out,input)).val = at_ := by omega
      have sub := U64.checked_sub_bv_spec (address (out,input)) base
      simp only [Option.bind_some]
      cases e : U64.checked_sub (address (out,input)) base with
      | none => rw [e] at sub; simp only [reduceCtorEq,false_iff]; have : (address (out,input)).val < base.val := sub; omega
      | some z =>
        rw [e] at sub
        obtain ⟨_,_,_⟩ := sub
        rw [Option.some.injEq,UScalar.eq_equiv]
        omega

/-- A number of 8 bytes, if they are all there. -/
theorem word_read {d : Slice Std.U8} {k : Std.Usize} {r : Option Std.U64} (h : bald_binary_read.read_u64_le d k = ok r) :
    match (generalizing := false) r with
    | none => d.val.length < k.val+8
    | some v => k.val+8 ≤ d.val.length ∧ v.val = Stub.unsigned (Stub.field d.val k.val 8) := by
  rcases cut d k 8#usize with ⟨short,got⟩ | ⟨fits,a,is,s,got,copy⟩
  · have read : bald_binary_read.read_u64_le d k = ok none := by
      simp [bald_binary_read.read_u64_le,got,core.option.Try.branch,core.option.FromResidual.from_residual]
    rw [read,ok.injEq] at h
    subst h; exact short
  · have read : bald_binary_read.read_u64_le d k = ok (some (core.num.U64.from_le_bytes a)) := by
      simp [bald_binary_read.read_u64_le,got,core.option.Try.branch,copy,core.result.Result.ok,lift]
    rw [read,ok.injEq] at h
    subst h; exact ⟨fits,by rw [Stub.word64 a,is]; rfl⟩

#print axioms value_read
#print axioms size_read
#print axioms symbol_placed
end FrameValue
