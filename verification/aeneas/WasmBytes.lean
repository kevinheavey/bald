import LebPut
import WasmBinary
import WasmLinkTablesItems
import WasmLinkTablesParts

/-! Numbers, blobs, names, section frames, memory types and addresses, as the
reference's codecs write them. -/
set_option linter.unusedSimpArgs false

open Aeneas Aeneas.Std Result bald_wasm_binary bald_wasm_memory_policy LinkBytes
open CoreLink (Codec)
namespace WasmBytes

private theorem unsigned_same : @bald_wasm_binary.bald_binary_write.write_uleb128 = @_root_.bald_binary_write.write_uleb128 := rfl

private theorem signed_same : @bald_wasm_binary.bald_binary_write.write_sleb128 = @_root_.bald_binary_write.write_sleb128 := rfl

theorem uint_put (out : Buffer) (n : Std.U32) : Puts out (Codec.u32.put n.val) (binary.uint out n) := by
  have same : (core.convert.num.FromU64U32.from n).val = n.val :=
    (BitVec.toNat_setWidth 64 n.bv).trans (Nat.mod_eq_of_lt (by have : n.val < 2 ^ 32 := by scalar_tac
                                                                change n.val < _; omega))
  rw [← same]
  simp only [binary.uint,lift,bind_ok,unsigned_same]
  exact LebPut.write_uleb128_put out _

theorem sint_put (out : Buffer) (n : Std.I32) : Puts out ((Codec.signed 32).put n.val) (binary.sint out n) := by
  have same : (core.convert.num.FromI64I32.from n).val = n.val := BitVec.toInt_signExtend_of_le (by decide)
  rw [← same]
  simp only [binary.sint,lift,bind_ok,signed_same]
  exact LebPut.write_sleb128_put out _

/-- The size of a blob must fit in 32 bits, or the program stops. -/
theorem blob_put (out : Buffer) (s : Slice Std.U8) (small : s.val.length < 2 ^ 32) :
    Puts out (Codec.blob.put (bytes s.val)) (binary.blob out s) := by
  obtain ⟨r,cast,fits,-⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec (Slice.len s))
  obtain ⟨n,rfl,value⟩ := fits (by change s.val.length ≤ _; scalar_tac)
  have value : n.val = s.val.length := value
  have := (uint_put out n).bind fun w => Puts.extend w s
  rw [value] at this
  refine Puts.as (by simpa [Codec.blob,Codec.u32,Codec.unsigned] using this) ?_
  simp only [binary.blob,cast,bind_ok,core.result.Result.expect]

/-- The reference holds a name's bytes as characters. -/
def named (s : Str) : String := CoreLink.spell (bytes s.val)

theorem name_put (out : Buffer) (s : Str) (small : s.val.length < 2 ^ 32) :
    Puts out (Codec.name.put (named s)) (binary.name out s) := by
  rw [show Codec.name.put (named s) = Codec.blob.put (bytes s.val) by simp only [Codec.name,named,CoreLink.plain_spell]]
  exact (blob_put out s small).as (Straight.pass rfl _)

theorem section_put (out : Buffer) (id : Std.U8) (s : Slice Std.U8) (small : s.val.length < 2 ^ 32) :
    Puts out (WasmLink.Tables.frames.put #[(raw id,bytes s.val)]) (binary.section out id s) := by
  have := (Puts.push out id).bind fun w => blob_put w s small
  simpa [WasmLink.Tables.frames,Codec.all,Codec.pair,Codec.byte,binary.section] using this

/-- The reference's limits for a memory. -/
def limits (m : MemoryType) : WasmLink.Limits where
  min := m.initial.val
  max := match m.growth with
    | .Unbounded => none
    | .Bounded n | .Shared n => some n.val
  shared := match m.growth with
    | .Shared _ => true
    | _ => false
  wide := m.memory64
  page := match m.page with
    | .Byte => some 0
    | .Standard => none

private def flags (m : MemoryType) : Std.U32 :=
  UScalar.ofNatCore (WasmLink.Tables.Limits.flags (limits m)) (by
    have (b : Bool) : b.toNat ≤ 1 := Bool.toNat_le b
    have a := this (limits m).max.isSome
    have b := this (limits m).shared
    have c := this (limits m).wide
    have d := this (limits m).page.isSome
    change _ < 2 ^ 32
    unfold WasmLink.Tables.Limits.flags
    omega)

theorem byte_page : PageSize.Insts.CoreCmpPartialEqPageSize.eq .Byte .Byte = ok true ∧
    PageSize.Insts.CoreCmpPartialEqPageSize.eq .Standard .Byte = ok false := by
  constructor <;> simp [PageSize.Insts.CoreCmpPartialEqPageSize.eq,Discriminant.read_discriminant,PageSize.read_discriminant]

private def parts (m : MemoryType) : ByteArray :=
  CoreLink.single (.ofNat (WasmLink.Tables.Limits.flags (limits m))) ++ (CoreLink.putUnsigned m.initial.val ++
    (((limits m).max.map CoreLink.putUnsigned).getD .empty ++ ((limits m).page.map CoreLink.putUnsigned).getD .empty))

private theorem parts_eq (m : MemoryType) : WasmLink.Tables.limits.put (limits m) = parts m := by
  obtain ⟨min,growth,page,wide⟩ := m
  cases growth <;> cases page <;> cases wide <;>
    simp [WasmLink.Tables.limits,Codec.choice,Codec.byte,limits,WasmLink.Tables.Limits.flags,Codec.form,Codec.pair,
      Codec.optional,Codec.const,Codec.u32,Codec.unsigned,parts]

theorem memory_type_put (out : Buffer) (m : MemoryType) :
    Puts out (WasmLink.Tables.limits.put (limits m)) (binary.memory_type out m) := by
  have small : WasmLink.Tables.Limits.flags (limits m) < 128 := by
    unfold WasmLink.Tables.Limits.flags
    have (b : Bool) : b.toNat ≤ 1 := Bool.toNat_le b
    have a := this (limits m).max.isSome
    have b := this (limits m).shared
    have c := this (limits m).wide
    have d := this (limits m).page.isSome
    omega
  have first : Puts out (CoreLink.single (.ofNat (WasmLink.Tables.Limits.flags (limits m)))) (binary.uint out (flags m)) := by
    have := uint_put out (flags m)
    rw [show Codec.u32.put (flags m).val = CoreLink.putUnsigned (flags m).val from rfl,CoreLink.putUnsigned,
      show (flags m).val = WasmLink.Tables.Limits.flags (limits m) from UScalar.ofNatCore_val_eq _,ite_eq_left small] at this
    exact this
  have number (w : Buffer) (n : Std.U64) : Puts w (CoreLink.putUnsigned n.val) (bald_wasm_binary.bald_binary_write.write_uleb128 w n) := by
    rw [unsigned_same]
    exact LebPut.write_uleb128_put w n
  have page (w : Buffer) : Puts w (CoreLink.putUnsigned 0) (binary.uint w 0#u32) := uint_put w 0#u32
  rw [parts_eq]
  obtain ⟨min,growth,custom,wide⟩ := m
  have flag (n : Std.U32) (h : n = flags ⟨min,growth,custom,wide⟩) :
      Puts out (CoreLink.single (.ofNat (WasmLink.Tables.Limits.flags (limits ⟨min,growth,custom,wide⟩)))) (binary.uint out n) := h ▸ first
  clear first small
  unfold parts
  cases growth <;> cases custom <;> cases wide
  all_goals
    straight [binary.memory_type,MemoryType.maximum,MemoryType.impl.page,byte_page.1,byte_page.2,
      MemoryType.shared,MemoryType.impl.memory64,MemoryType.impl.initial,core.option.Option.is_some]
    refine (flag _ ?_).bind fun w => (number w min).bind fun w => ?_
    · apply UScalar.eq_of_val_eq
      rw [flags,UScalar.ofNatCore_val_eq]
      simp only [limits,WasmLink.Tables.Limits.flags,Option.isSome]
      decide
    first
    | simpa [limits] using (number w _).bind fun w => page w
    | simpa [limits] using number w _
    | simpa [limits] using page w
    | simpa [limits] using Puts.done w

/-- The reference's instruction for an address. -/
def address : binary.Pointer → WasmLink.Tables.Constant
  | .Narrow n => .i32 (UScalar.hcast .I32 n).val
  | .Wide n => .i64 (UScalar.hcast .I64 n).val

theorem instruction_put (out : Buffer) (p : binary.Pointer) :
    Puts out (WasmLink.Tables.constant.put (address p)) (binary.Pointer.instruction p out) := by
  cases p with
  | Narrow n =>
    have same : (core.convert.num.FromI64I32.from (UScalar.hcast .I32 n)).val = (UScalar.hcast .I32 n).val :=
      BitVec.toInt_signExtend_of_le (by decide)
    have := (Puts.push out 65#u8).bind fun w => LebPut.write_sleb128_put w (core.convert.num.FromI64I32.from (UScalar.hcast .I32 n))
    rw [same,raw_ofNat _ 65 rfl] at this
    exact this.as (by simp only [binary.Pointer.instruction,signed_same,lift,bind_ok]; rfl)
  | Wide n =>
    have := (Puts.push out 66#u8).bind fun w => LebPut.write_sleb128_put w (UScalar.hcast .I64 n)
    rw [raw_ofNat _ 66 rfl] at this
    exact this.as (by simp only [binary.Pointer.instruction,signed_same,lift,bind_ok]; rfl)

theorem expression_put (out : Buffer) (p : binary.Pointer) :
    Puts out (WasmLink.Tables.expression [address p]) (binary.Pointer.expression p out) := by
  have := (instruction_put out p).bind fun w => Puts.push w 11#u8
  rw [raw_ofNat _ 11 rfl] at this
  simpa [WasmLink.Tables.expression,WasmLink.Tables.constants,binary.Pointer.expression] using this

private theorem same_size (n : Nat) : (CoreLink.putUnsigned n).size = (Wasm.Wire.leb n).length := by
  rw [← LebPut.unsigned,bytes_size]

theorem uint_len_size (n : Std.U32) : ∃ k, binary.uint_len n = ok k ∧ k.val = (Codec.u32.put n.val).size := by
  have small : n.val < 2 ^ 32 := by scalar_tac
  have odd : (n ||| 1#u32).val = n.val ||| 1 := UScalar.val_or _ _
  have ne : n.val ||| 1 ≠ 0 := by have := (Nat.right_le_or : 1 ≤ n.val ||| 1); omega
  have least : n.val ≤ n.val ||| 1 := Nat.left_le_or
  have most (k : Nat) (h : n.val < 2 ^ k) (pos : 0 < k) : n.val ||| 1 < 2 ^ k :=
    Nat.or_lt_two_pow h (Nat.one_lt_two_pow (by omega))
  have low := Nat.pow_log_le_self 2 ne
  have high := Nat.lt_pow_succ_log_self (b := 2) (by decide) (n.val ||| 1)
  have top : Nat.log 2 (n.val ||| 1) < 32 := Nat.log_lt_of_lt_pow ne (most 32 small (by decide))
  have zeros : (core.num.U32.leading_zeros (n ||| 1#u32)).val = 31 - Nat.log 2 (n.val ||| 1) := by
    have nonzero : (n ||| 1#u32).bv ≠ 0 := fun h => ne (by rw [← odd]; exact congrArg BitVec.toNat h)
    unfold core.num.U32.leading_zeros Aeneas.Std.BitVec.leadingZeros
    rw [ite_eq_right nonzero]
    change (32 - Nat.log 2 (n ||| 1#u32).val - 1) % 2 ^ 32 = _
    rw [odd]
    omega
  obtain ⟨d,sub,wrap,left⟩ := Straight.minus32 32#u32 (core.num.U32.leading_zeros (n ||| 1#u32))
    (by rw [zeros]; change _ ≤ 32; omega)
  have left : d.val = Nat.log 2 (n.val ||| 1) + 1 := by rw [left,zeros]; change 32 - _ = _; omega
  obtain ⟨z,div,lo,hi⟩ := Straight.result (UScalar.div_ceil.spec_bounds d 7#u32 (by decide))
  have lo : d.val ≤ z.val * 7 := lo
  have hi : z.val * 7 < d.val + 7 := hi
  have cast : (UScalar.cast .Usize z).val = z.val := by
    rw [UScalar.cast_val_eq]
    have : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := by scalar_tac
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨UScalar.cast .Usize z,?_,?_⟩
  · simp only [binary.uint_len,lift,bind_ok,sub,wrap]
    exact Straight.pass div _
  · rw [cast]
    change _ = (CoreLink.putUnsigned n.val).size
    rw [same_size]
    apply Nat.le_antisymm
    · obtain ⟨pos,fits⟩ := (Wasm.Wire.width n.val _).mp (Nat.le_refl _)
      generalize (Wasm.Wire.leb n.val).length = l at pos fits
      rw [show 128 ^ l = 2 ^ (7 * l) by rw [Nat.pow_mul]] at fits
      have := (Nat.pow_lt_pow_iff_right (a := 2) (by decide)).mp (low.trans_lt (most (7 * l) fits (by omega)))
      omega
    · refine (Wasm.Wire.width n.val _).mpr ⟨by omega,?_⟩
      rw [show 128 ^ z.val = 2 ^ (7 * z.val) by rw [Nat.pow_mul]]
      exact (least.trans_lt high).trans_le (Nat.pow_le_pow_right (by decide) (by omega))

private theorem mark (n : Std.U32) : UScalar.cast .U8 n ||| 128#u8 = Wasm.Wire.part n.val true := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.val_or,UScalar.cast_val_eq,Wasm.Wire.partVal]
  exact Wasm.Wire.topBit _

private theorem unmark (n : Std.U8) : (n &&& 127#u8).val = n.val % 128 := by
  rw [UScalar.val_and]
  exact Nat.and_two_pow_sub_one_eq_mod n.val 7

theorem uint_bytes_put (n : Std.U32) : ∃ (field : Std.Array Std.U8 5#usize) (k : Std.Usize), binary.uint_bytes n = ok (field,k) ∧
    k.val ≤ 5 ∧ bytes (field.val.take k.val) = Codec.u32.put n.val := by
  rw [show Codec.u32.put n.val = bytes (Wasm.Wire.leb n.val) from (LebPut.unsigned n.val).symm]
  by_cases one : n < 128#u32
  · refine ⟨_,_,by simp only [binary.uint_bytes,one,ite_true,lift,bind_ok]; rfl,by decide,?_⟩
    have one : n.val < 128 := one
    rw [Wasm.Wire.leb,ite_eq_left one]
    refine congrArg (fun b => bytes [b]) (UScalar.eq_of_val_eq ?_)
    rw [UScalar.cast_val_eq,Wasm.Wire.partVal]
    change n.val % 256 = n.val % 128 + 0
    omega
  · obtain ⟨k,len,size⟩ := uint_len_size n
    change k.val = (CoreLink.putUnsigned n.val).size at size
    rw [same_size] at size
    have large : 128 ≤ n.val := by simpa using one
    have small : n.val < 2 ^ 32 := by scalar_tac
    have few : k.val ≤ 5 := by rw [size]; exact (Wasm.Wire.width _ _).mpr ⟨by decide,by omega⟩
    have some_ : 2 ≤ k.val := by
      by_contra h
      have := (Wasm.Wire.width n.val 1).mp (by omega)
      omega
    obtain ⟨j,sub,wrap,left⟩ := Straight.minusSize k 1#usize (by change 1 ≤ _; omega)
    have left : j.val = k.val - 1 := left
    have inside : j.val < 5 := by omega
    let digits : Std.Array Std.U8 5#usize := Array.make 5#usize [UScalar.cast .U8 n ||| 128#u8,
      UScalar.cast .U8 (⟨n.bv >>> 7⟩ : Std.U32) ||| 128#u8,UScalar.cast .U8 (⟨n.bv >>> 14⟩ : Std.U32) ||| 128#u8,
      UScalar.cast .U8 (⟨n.bv >>> 21⟩ : Std.U32) ||| 128#u8,UScalar.cast .U8 (⟨n.bv >>> 28⟩ : Std.U32)]
    obtain ⟨last,read,at_⟩ := Straight.result (Std.Array.index_usize_spec digits j (by simpa using inside))
    obtain ⟨field,store,made⟩ := Straight.result (Std.Array.update_spec digits j (last &&& 127#u8) (by simpa using inside))
    refine ⟨field,k,?_,few,?_⟩
    · simp only [binary.uint_bytes,ite_eq_right one,len,bind_ok]
      straight [bind_ok]
      simp only [sub,wrap,bind_ok]
      exact (Straight.pass read _).trans (Straight.pass store _)
    · have cut (i : Nat) : (⟨n.bv >>> i⟩ : Std.U32).val = n.val / 2 ^ i := by
        rw [← Nat.shiftRight_eq_div_pow]
        exact BitVec.toNat_ushiftRight n.bv i
      have all : digits.val = [Wasm.Wire.part n.val true,Wasm.Wire.part (n.val / 2 ^ 7) true,Wasm.Wire.part (n.val / 2 ^ 14) true,
          Wasm.Wire.part (n.val / 2 ^ 21) true,UScalar.cast .U8 (⟨n.bv >>> 28⟩ : Std.U32)] := by
        rw [← cut 7,← cut 14,← cut 21,← mark,← mark,← mark,← mark]
        rfl
      have stored : field.val = digits.val.set j.val (last &&& 127#u8) := by rw [made]; simp
      have under : n.val < 128 ^ k.val := by rw [size]; exact ((Wasm.Wire.width _ _).mp (Nat.le_refl _)).2
      have over : ¬n.val < 128 ^ (k.val - 1) := fun h => by
        have := (Wasm.Wire.width n.val (k.val - 1)).mpr ⟨by omega,h⟩
        omega
      have final (b : Bool) (m : Nat) (h : m < 128) (e : last = Wasm.Wire.part m b) : last &&& 127#u8 = Wasm.Wire.part m false := by
        apply UScalar.eq_of_val_eq
        rw [unmark,e,Wasm.Wire.partVal,Wasm.Wire.partVal]
        cases b <;> simp
      rw [stored,left]
      simp only [left] at at_
      have cases_ : k.val = 2 ∨ k.val = 3 ∨ k.val = 4 ∨ k.val = 5 := by omega
      rcases cases_ with h | h | h | h <;> rw [h] at under over ⊢ <;> simp only [h,all] at at_ ⊢
      · rw [final true _ (by omega) at_]
        rw [Wasm.Wire.leb,ite_eq_right (by omega),Wasm.Wire.leb,ite_eq_left (by omega)]
        rfl
      · rw [final true _ (by omega) at_,Wasm.Wire.pair _ (by omega),Wasm.Wire.leb,ite_eq_left (by omega)]
        rfl
      · rw [final true _ (by omega) at_,Wasm.Wire.pair _ (by omega),Wasm.Wire.leb,ite_eq_right (by omega),
          Wasm.Wire.leb,ite_eq_left (by omega),Nat.div_div_eq_div_mul]
        rfl
      · have top : UScalar.cast .U8 (⟨n.bv >>> 28⟩ : Std.U32) = Wasm.Wire.part (n.val / 2 ^ 28) false := by
          apply UScalar.eq_of_val_eq
          rw [UScalar.cast_val_eq,Wasm.Wire.partVal,cut]
          change _ % 256 = _ % 128 + 0
          omega
        rw [final false _ (by omega) (at_.trans top),Wasm.Wire.pair _ (by omega),Wasm.Wire.pair _ (by omega),
          Wasm.Wire.leb,ite_eq_left (by omega),Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul]
        rfl

#print axioms uint_put
#print axioms sint_put
#print axioms blob_put
#print axioms name_put
#print axioms section_put
#print axioms memory_type_put
#print axioms expression_put
#print axioms uint_len_size
#print axioms uint_bytes_put

end WasmBytes
