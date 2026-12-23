import WasmFieldKinds
import WasmLinkRelocProofs
import LeFields

/-! What `write` and `store` leave in a field is `Field.encode` of the Lean
linker, so a reader of the field finds the number that was stored. -/
open Aeneas Aeneas.Std Result bald_wasm_reloc_field
namespace WasmField
set_option linter.unusedSimpArgs false

/-- The same bytes as Lean's own. -/
def bytes (l : List Std.U8) : List UInt8 := l.map fun b => UInt8.ofNat b.val

theorem encode_congr (f : WasmLink.Field) {v w : Int}
    (h : v % (2^f.bits : Nat) = w % (2^f.bits : Nat)) : f.encode v = f.encode w := by
  have : f.number v = f.number w := by
    unfold WasmLink.Field.number WasmLink.wrap
    rw [h]
  unfold WasmLink.Field.encode
  rw [this]

private theorem copy (field source : Slice Std.U8) (h : field.val.length = source.val.length) :
    core.slice.Slice.copy_from_slice core.marker.CopyU8 field source = ok source := by
  obtain ⟨c,run,same⟩ := Straight.result
    (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 field source h)
  rw [run,same]

private theorem digits_unsigned (l : List Std.U8) :
    WasmLink.digits 256 l.length (Stub.unsigned l) = l.map UScalar.val := by
  induction l with
  | nil => rfl
  | cons b rest ih =>
    have := b.hBounds
    have small : b.val < 256 := by scalar_tac
    simp only [List.length_cons,WasmLink.digits,Stub.unsigned,List.map_cons]
    rw [← ih]
    congr 1
    · omega
    · congr 1; omega

private theorem marked (b : BitVec 8) : (b ||| 128#8).toNat = b.toNat % 128 + 128 := by
  revert b; decide

private theorem group (v : Std.U64) (n : Nat) :
    ((UScalar.cast .U8 (⟨v.bv >>> n⟩ : Std.U64)) ||| 128#u8).val = v.val / 2^n % 128 + 128 := by
  refine (marked ((v.bv >>> n).setWidth 8)).trans ?_
  rw [BitVec.toNat_setWidth,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  change v.val / 2^n % 2^8 % 128 + 128 = _
  omega

private theorem group0 (v : Std.U64) :
    ((UScalar.cast .U8 v) ||| 128#u8).val = v.val % 128 + 128 := by
  refine (marked (v.bv.setWidth 8)).trans ?_
  rw [BitVec.toNat_setWidth]
  change v.val % 2^8 % 128 + 128 = _
  omega

private theorem last (v : Std.U64) (n : Nat) (sign : Std.U8) :
    ((UScalar.cast .U8 (⟨v.bv >>> n⟩ : Std.U64)) ||| sign).val = (v.val / 2^n % 256) ||| sign.val := by
  rw [UScalar.val_or]
  congr 1
  change ((v.bv >>> n).setWidth 8).toNat = _
  rw [BitVec.toNat_setWidth,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  rfl

private theorem top (v : Std.U64) (n : Nat) (low : n < 64) :
    (v &&& (⟨(1#u64 : Std.U64).bv <<< n⟩ : Std.U64) != 0#u64) = decide (v.val / 2^n % 2 = 1) := by
  have bit : (v &&& (⟨(1#u64 : Std.U64).bv <<< n⟩ : Std.U64)).val = v.val &&& 2^n := by
    rw [UScalar.val_and]
    congr 1
    change (1#64 <<< n).toNat = 2^n
    rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
    change 1 % 2^64 * 2^n % 2^64 = 2^n
    rw [Nat.one_mod_two_pow (by decide),Nat.one_mul]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) low)
  rw [Bool.eq_iff_iff]
  simp only [bne_iff_ne,ne_eq,decide_eq_true_eq,UScalar.eq_equiv,bit,Nat.and_two_pow]
  change ¬ (v.val.testBit n).toNat * 2^n = 0 ↔ _
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have := Nat.two_pow_pos n
  by_cases h : v.val / 2^n % 2 = 1 <;> simp [h]

private theorem low32 (v : Std.U64) (h : v.val < 2^32) : v &&& 4294967295#u64 = v := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.val_and]
  exact (Nat.and_two_pow_sub_one_eq_mod v.val 32).trans (Nat.mod_eq_of_lt h)

private theorem leb32 {kind : Std.U8} {field : Slice Std.U8} {v : Std.U64} {s : Bool}
    (enc : RelocEncoding.for_kind kind = ok .Leb32) (sgn : signed kind = ok s)
    (len : field.val.length = 5) (small : v.val < 2^32) :
    ∃ out, write kind field v = ok (.Ok (),out) ∧ bytes out.val = WasmLink.Field.encode ⟨true,false,s⟩ v.val := by
  have size : Slice.len field = 5#usize := UScalar.eq_of_val_eq (by simpa using len)
  let sign : Std.U8 := if s && decide (v.val / 2^31 % 2 = 1) then 112#u8 else 0#u8
  let made : Std.Array Std.U8 5#usize := Array.make 5#usize [
    UScalar.cast .U8 v ||| 128#u8,
    UScalar.cast .U8 (⟨v.bv >>> 7⟩ : Std.U64) ||| 128#u8,
    UScalar.cast .U8 (⟨v.bv >>> 14⟩ : Std.U64) ||| 128#u8,
    UScalar.cast .U8 (⟨v.bv >>> 21⟩ : Std.U64) ||| 128#u8,
    UScalar.cast .U8 (⟨v.bv >>> 28⟩ : Std.U64) ||| sign]
  refine ⟨Array.to_slice made,?_,?_⟩
  · have moved := copy field (Array.to_slice made) (by rw [len]; rfl)
    simp only [write,enc,bind_ok,size,RelocEncoding.width,bne_self_eq_false,Bool.false_eq_true,ite_false,
      RelocEncoding.truncate,low32 v small,sgn]
    cases s <;> by_cases h : v.val / 2^31 % 2 = 1 <;>
      simp only [sign,made,h,decide_true,decide_false,Bool.true_and,Bool.false_and,ite_true,Bool.false_eq_true,ite_false] at moved ⊢ <;>
      straight [ite_true,ite_false,Bool.false_eq_true,show (31#i32 : Std.I32).toNat = 31 from rfl,
        show (7#i32 : Std.I32).toNat = 7 from rfl,show (14#i32 : Std.I32).toNat = 14 from rfl,
        show (21#i32 : Std.I32).toNat = 21 from rfl,show (28#i32 : Std.I32).toNat = 28 from rfl,
        top v 31 (by decide),h,decide_true,decide_false,moved]
  · change bytes [UScalar.cast .U8 v ||| 128#u8,
      UScalar.cast .U8 (⟨v.bv >>> 7⟩ : Std.U64) ||| 128#u8,
      UScalar.cast .U8 (⟨v.bv >>> 14⟩ : Std.U64) ||| 128#u8,
      UScalar.cast .U8 (⟨v.bv >>> 21⟩ : Std.U64) ||| 128#u8,
      UScalar.cast .U8 (⟨v.bv >>> 28⟩ : Std.U64) ||| sign] = WasmLink.mark (WasmLink.digits 128 5 _)
    simp only [bytes,List.map_cons,List.map_nil,group]
    simp only [last]
    simp only [group0]
    change WasmLink.mark [v.val % 128,v.val / 2^7 % 128,v.val / 2^14 % 128,
        v.val / 2^21 % 128,(v.val / 2^28 % 256) ||| sign.val] = _
    have join : ∀ b < 16, b ||| 112 = b + 112 := by decide
    have join := join (v.val / 2^28 % 256) (by omega)
    congr 1
    simp only [WasmLink.digits,WasmLink.Field.number,WasmLink.wrap,WasmLink.Field.bits,WasmLink.Field.base,
      WasmLink.Field.width,List.cons.injEq,and_true]
    cases s <;> by_cases h : v.val / 2^31 % 2 = 1 <;>
      simp only [sign,h,decide_true,decide_false,Bool.true_and,Bool.false_and,ite_true,Bool.false_eq_true,
        ite_false,true_and,false_and] <;>
      first
      | (change _ ∧ _ ∧ _ ∧ _ ∧ (_ ||| 112) = _
         rw [join]
         refine ⟨?_,?_,?_,?_,?_⟩ <;> split <;> omega)
      | (change _ ∧ _ ∧ _ ∧ _ ∧ (_ ||| 0) = _
         rw [Nat.or_zero]
         refine ⟨?_,?_,?_,?_,?_⟩ <;> (try split) <;> omega)

private theorem leb64 {kind : Std.U8} {field : Slice Std.U8} {v : Std.U64} {s : Bool}
    (enc : RelocEncoding.for_kind kind = ok .Leb64) (sgn : signed kind = ok s)
    (len : field.val.length = 10) :
    ∃ out, write kind field v = ok (.Ok (),out) ∧ bytes out.val = WasmLink.Field.encode ⟨true,true,s⟩ v.val := by
  have size : Slice.len field = 10#usize := UScalar.eq_of_val_eq (by simpa using len)
  have small : v.val < 2^64 := v.hBounds
  let sign : Std.U8 := if s && decide (v.val / 2^63 % 2 = 1) then 126#u8 else 0#u8
  let made : Std.Array Std.U8 10#usize := Array.make 10#usize [
    UScalar.cast .U8 v ||| 128#u8,
    UScalar.cast .U8 (⟨v.bv >>> 7⟩ : Std.U64) ||| 128#u8,
    UScalar.cast .U8 (⟨v.bv >>> 14⟩ : Std.U64) ||| 128#u8,
    UScalar.cast .U8 (⟨v.bv >>> 21⟩ : Std.U64) ||| 128#u8,
    UScalar.cast .U8 (⟨v.bv >>> 28⟩ : Std.U64) ||| 128#u8,
    UScalar.cast .U8 (⟨v.bv >>> 35⟩ : Std.U64) ||| 128#u8,
    UScalar.cast .U8 (⟨v.bv >>> 42⟩ : Std.U64) ||| 128#u8,
    UScalar.cast .U8 (⟨v.bv >>> 49⟩ : Std.U64) ||| 128#u8,
    UScalar.cast .U8 (⟨v.bv >>> 56⟩ : Std.U64) ||| 128#u8,
    UScalar.cast .U8 (⟨v.bv >>> 63⟩ : Std.U64) ||| sign]
  refine ⟨Array.to_slice made,?_,?_⟩
  · have moved := copy field (Array.to_slice made) (by rw [len]; rfl)
    simp only [write,enc,bind_ok,size,RelocEncoding.width,bne_self_eq_false,Bool.false_eq_true,ite_false,
      RelocEncoding.truncate,sgn]
    cases s <;> by_cases h : v.val / 2^63 % 2 = 1 <;>
      simp only [sign,made,h,decide_true,decide_false,Bool.true_and,Bool.false_and,ite_true,Bool.false_eq_true,ite_false] at moved ⊢ <;>
      straight [ite_true,ite_false,Bool.false_eq_true,show (7#i32 : Std.I32).toNat = 7 from rfl,
        show (14#i32 : Std.I32).toNat = 14 from rfl,
        show (21#i32 : Std.I32).toNat = 21 from rfl,
        show (28#i32 : Std.I32).toNat = 28 from rfl,
        show (35#i32 : Std.I32).toNat = 35 from rfl,
        show (42#i32 : Std.I32).toNat = 42 from rfl,
        show (49#i32 : Std.I32).toNat = 49 from rfl,
        show (56#i32 : Std.I32).toNat = 56 from rfl,
        show (63#i32 : Std.I32).toNat = 63 from rfl,
        top v 63 (by decide),h,decide_true,decide_false,moved]
  · change bytes [UScalar.cast .U8 v ||| 128#u8,
      UScalar.cast .U8 (⟨v.bv >>> 7⟩ : Std.U64) ||| 128#u8,
      UScalar.cast .U8 (⟨v.bv >>> 14⟩ : Std.U64) ||| 128#u8,
      UScalar.cast .U8 (⟨v.bv >>> 21⟩ : Std.U64) ||| 128#u8,
      UScalar.cast .U8 (⟨v.bv >>> 28⟩ : Std.U64) ||| 128#u8,
      UScalar.cast .U8 (⟨v.bv >>> 35⟩ : Std.U64) ||| 128#u8,
      UScalar.cast .U8 (⟨v.bv >>> 42⟩ : Std.U64) ||| 128#u8,
      UScalar.cast .U8 (⟨v.bv >>> 49⟩ : Std.U64) ||| 128#u8,
      UScalar.cast .U8 (⟨v.bv >>> 56⟩ : Std.U64) ||| 128#u8,
      UScalar.cast .U8 (⟨v.bv >>> 63⟩ : Std.U64) ||| sign] = WasmLink.mark (WasmLink.digits 128 10 _)
    simp only [bytes,List.map_cons,List.map_nil,group]
    simp only [last]
    simp only [group0]
    change WasmLink.mark [v.val % 128,v.val / 2^7 % 128,v.val / 2^14 % 128,v.val / 2^21 % 128,v.val / 2^28 % 128,v.val / 2^35 % 128,v.val / 2^42 % 128,v.val / 2^49 % 128,v.val / 2^56 % 128,
        (v.val / 2^63 % 256) ||| sign.val] = _
    have join : ∀ b < 2, b ||| 126 = b + 126 := by decide
    have join := join (v.val / 2^63 % 256) (by omega)
    congr 1
    simp only [WasmLink.digits,WasmLink.Field.number,WasmLink.wrap,WasmLink.Field.bits,WasmLink.Field.base,
      WasmLink.Field.width,List.cons.injEq,and_true]
    cases s <;> by_cases h : v.val / 2^63 % 2 = 1 <;>
      simp only [sign,h,decide_true,decide_false,Bool.true_and,Bool.false_and,ite_true,Bool.false_eq_true,
        ite_false,true_and,false_and] <;>
      first
      | (change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ (_ ||| 126) = _
         rw [join]
         refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> split <;> omega)
      | (change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ (_ ||| 0) = _
         rw [Nat.or_zero]
         refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> (try split) <;> omega)

private theorem plain (l : List Std.U8) (v n : Nat) (len : l.length = n) (same : Stub.unsigned l = v) :
    bytes l = (WasmLink.digits 256 n v).map UInt8.ofNat := by
  subst len same
  rw [digits_unsigned,List.map_map]
  rfl

/-- The low half of a number, as a 32-bit field holds it. -/
theorem bytes32 (v : Std.U64) (small : v.val < 2^32) (s : Bool) :
    bytes (Array.to_slice (core.num.U32.to_le_bytes (UScalar.cast .U32 v))).val = WasmLink.Field.encode ⟨false,false,s⟩ v.val := by
  change bytes (LeFields.bytes (UScalar.cast .U32 v)).val = _
  rw [plain _ v.val 4 (LeFields.bytes_length _) (by
      rw [LeFields.bytes_value,UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt small)]
  change _ = (WasmLink.digits 256 4 _).map UInt8.ofNat
  congr 2
  simp only [WasmLink.Field.number,WasmLink.wrap,WasmLink.Field.bits,WasmLink.Field.base,WasmLink.Field.width,
    Bool.false_eq_true,ite_false,ite_true]
  split <;> omega

private theorem fixed32 {kind : Std.U8} {field : Slice Std.U8} {v : Std.U64}
    (enc : RelocEncoding.for_kind kind = ok .Fixed32) (len : field.val.length = 4) (small : v.val < 2^32) (s : Bool) :
    ∃ out, write kind field v = ok (.Ok (),out) ∧ bytes out.val = WasmLink.Field.encode ⟨false,false,s⟩ v.val := by
  have size : Slice.len field = 4#usize := UScalar.eq_of_val_eq (by simpa using len)
  refine ⟨LeFields.bytes (UScalar.cast .U32 v),?_,bytes32 v small s⟩
  have moved := copy field (LeFields.bytes (UScalar.cast .U32 v)) (by rw [len,LeFields.bytes_length])
  simp only [write,enc,bind_ok,size,RelocEncoding.width,bne_self_eq_false,Bool.false_eq_true,ite_false,
    RelocEncoding.truncate,low32 v small,lift]
  unfold LeFields.bytes at moved ⊢
  simp only [moved,bind_ok]

private theorem made64 (v : Std.U64) :
    (Array.to_slice (core.num.U64.to_le_bytes v)).val = v.bv.toLEBytes.map (@UScalar.mk .U8) := by
  simp [Array.to_slice,core.num.U64.to_le_bytes]

theorem bytes64 (v : Std.U64) (s : Bool) :
    bytes (Array.to_slice (core.num.U64.to_le_bytes v)).val = WasmLink.Field.encode ⟨false,true,s⟩ v.val := by
  have small : v.val < 2^64 := v.hBounds
  rw [plain _ v.val 8 (by rw [made64]; simp) (by
    rw [made64,← Stub.little]
    have same : (v.bv.toLEBytes.map (@UScalar.mk .U8)).map Std.U8.bv = v.bv.toLEBytes := by
      rw [List.map_map]; exact List.map_id _
    rw [same,BitVec.fromLEBytes_toLEBytes (by decide)]
    simp)]
  change _ = (WasmLink.digits 256 8 _).map UInt8.ofNat
  congr 2
  simp only [WasmLink.Field.number,WasmLink.wrap,WasmLink.Field.bits,WasmLink.Field.base,WasmLink.Field.width,
    Bool.false_eq_true,ite_false,ite_true]
  split <;> omega

private theorem fixed64 {kind : Std.U8} {field : Slice Std.U8} {v : Std.U64}
    (enc : RelocEncoding.for_kind kind = ok .Fixed64) (len : field.val.length = 8) (s : Bool) :
    ∃ out, write kind field v = ok (.Ok (),out) ∧ bytes out.val = WasmLink.Field.encode ⟨false,true,s⟩ v.val := by
  have size : Slice.len field = 8#usize := UScalar.eq_of_val_eq (by simpa using len)
  have eight : (Array.to_slice (core.num.U64.to_le_bytes v)).val.length = 8 := by rw [made64]; simp
  refine ⟨Array.to_slice (core.num.U64.to_le_bytes v),?_,bytes64 v s⟩
  simp only [write,enc,bind_ok,size,RelocEncoding.width,bne_self_eq_false,Bool.false_eq_true,ite_false,
    RelocEncoding.truncate,lift,copy field _ (len.trans eight.symm)]

theorem width_ok (f : WasmLink.Field) : ∃ w, RelocEncoding.width (encoding f) = ok w ∧ w.val = f.width := by
  rcases f with ⟨_ | _, _ | _, _⟩ <;> exact ⟨_,rfl,rfl⟩

/-- The low bits of a value, which are all that a 32-bit field has room for. -/
theorem truncate_ok (f : WasmLink.Field) (v : Std.U64) :
    ∃ w, RelocEncoding.truncate (encoding f) v = ok w ∧ w.val = v.val % 2^f.bits := by
  have whole : v.val < 2^64 := v.hBounds
  have half : (v &&& 4294967295#u64).val = v.val % 2^32 := by
    rw [UScalar.val_and]
    exact Nat.and_two_pow_sub_one_eq_mod v.val 32
  rcases f with ⟨_ | _, _ | _, _⟩
  · exact ⟨_,rfl,half⟩
  · exact ⟨_,rfl,(Nat.mod_eq_of_lt whole).symm⟩
  · exact ⟨_,rfl,half⟩
  · exact ⟨_,rfl,(Nat.mod_eq_of_lt whole).symm⟩

private theorem write_small {kind : Std.U8} {field : Slice Std.U8} {v : Std.U64} {r : WasmLink.Rule}
    (known : WasmLink.rule kind.val = some r) (len : field.val.length = r.field.width)
    (small : v.val < 2^r.field.bits) (index : kind.val = 6 → v.val < 2^31) :
    ∃ out, write kind field v = ok (.Ok (),out) ∧ bytes out.val = r.field.encode v.val := by
  have enc := encoding_ok known
  have sgn := signed_ok known
  have heap : kind.val = 6 → r.field = WasmLink.uleb32 := by
    intro six
    rw [six] at known
    have row := Option.some.inj known
    rw [← row]
  rcases h : r.field with ⟨_ | _, _ | _, s⟩ <;> rw [h] at enc sgn len small heap
  · exact fixed32 enc len small s
  · exact fixed64 enc len s
  · obtain ⟨out,run,same⟩ := leb32 enc sgn len small
    refine ⟨out,run,same.trans ?_⟩
    by_cases six : kind.val = 6
    · have row := heap six
      have few := index six
      simp only [WasmLink.uleb32,WasmLink.Field.mk.injEq,true_and] at row
      subst row
      have a : WasmLink.Field.number ⟨true,false,true⟩ v.val = v.val :=
        WasmLink.number_exact _ _ (by simp [WasmLink.Field.bits]) (by simp [WasmLink.Field.bits]; omega)
      have b : WasmLink.Field.number ⟨true,false,false⟩ v.val = v.val :=
        WasmLink.number_exact _ _ (by simp) (by simp [WasmLink.Field.bits]; omega)
      simp only [six,decide_true,Bool.or_true,Bool.and_true]
      change WasmLink.mark (WasmLink.digits 128 5 (WasmLink.Field.number ⟨true,false,true⟩ v.val % _).toNat) =
        WasmLink.mark (WasmLink.digits 128 5 (WasmLink.Field.number ⟨true,false,false⟩ v.val % _).toNat)
      rw [a,b]
      rfl
    · simp only [six,decide_false,Bool.or_false,Bool.true_and]
  · obtain ⟨out,run,same⟩ := leb64 enc sgn len
    refine ⟨out,run,same.trans ?_⟩
    have not_six : ¬ kind.val = 6 := fun six => by simpa [WasmLink.uleb32] using heap six
    simp only [not_six,decide_false,Bool.or_false,Bool.true_and]

/-- `write` fills a field in as the Lean linker does. It refuses another
width and a number that the field has no room for, and then changes nothing. -/
theorem write_field {kind : Std.U8} {field : Slice Std.U8} {v : Std.U64} {r : WasmLink.Rule}
    (known : WasmLink.rule kind.val = some r) (index : kind.val = 6 → v.val < 2^31) :
    if field.val.length = r.field.width ∧ v.val < 2^r.field.bits then
      ∃ out, write kind field v = ok (.Ok (),out) ∧ bytes out.val = r.field.encode v.val
    else ∃ e, write kind field v = ok (.Err e,field) := by
  split
  next ok => exact write_small known ok.1 ok.2 index
  next bad =>
    obtain ⟨w,width,wv⟩ := width_ok r.field
    obtain ⟨t,cut,tv⟩ := truncate_ok r.field v
    by_cases len : field.val.length = r.field.width
    · have big : ¬ v.val < 2^r.field.bits := fun h => bad ⟨len,h⟩
      have ne : (t != v) = true := by
        rw [bne_iff_ne]
        intro e
        rw [e] at tv
        exact big (tv ▸ Nat.mod_lt _ (Nat.two_pow_pos _))
      have same : Slice.len field = w := UScalar.eq_of_val_eq (by simpa [wv] using len)
      refine ⟨toStr "32-bit relocation overflow",?_⟩
      simp only [write,encoding_ok known,bind_ok,width,same,bne_self_eq_false,Bool.false_eq_true,
        ite_false,cut,ne,ite_true]
    · have ne : (Slice.len field != w) = true := by
        rw [bne_iff_ne]
        intro e
        exact len (by rw [← wv,← e]; simp)
      refine ⟨toStr "invalid relocation field width",?_⟩
      simp only [write,encoding_ok known,bind_ok,width,ne,ite_true]

/-- `store` accepts any number and leaves what the Lean linker would, given
the number modulo 2^64. -/
theorem store_field {kind : Std.U8} {field : Slice Std.U8} {v : Std.U64} {r : WasmLink.Rule} (n : Int)
    (known : WasmLink.rule kind.val = some r) (len : field.val.length = r.field.width)
    (value : (v.val : Int) = n % 2^64) (index : kind.val = 6 → n % 2^32 < 2^31) :
    ∃ out, store kind field v = ok (.Ok (),out) ∧ bytes out.val = r.field.encode n := by
  obtain ⟨t,cut,tv⟩ := truncate_ok r.field v
  have bits : r.field.bits = 32 ∨ r.field.bits = 64 := by
    unfold WasmLink.Field.bits; split <;> simp
  obtain ⟨out,run,same⟩ := write_small (v := t) known len (tv ▸ Nat.mod_lt _ (Nat.two_pow_pos _)) (by
    intro six
    have := index six
    rcases bits with b | b <;> rw [b] at tv
    · omega
    · rw [six] at known
      have row := Option.some.inj known
      rw [← row] at b
      exact absurd b (by decide))
  refine ⟨out,?_,same.trans (encode_congr _ ?_)⟩
  · simp only [store,encoding_ok known,bind_ok,cut,run]
  · rcases bits with b | b <;> rw [b] at tv ⊢ <;> omega

/-- So an engine that reads the field finds the number. -/
theorem store_reads {kind : Std.U8} {field : Slice Std.U8} {v : Std.U64} {r : WasmLink.Rule} (n : Int)
    (known : WasmLink.rule kind.val = some r) (len : field.val.length = r.field.width)
    (value : (v.val : Int) = n % 2^64) (index : kind.val = 6 → n % 2^32 < 2^31) :
    ∃ out, store kind field v = ok (.Ok (),out) ∧ out.val.length = field.val.length ∧
      r.field.read (bytes out.val) = some (r.field.number n) := by
  obtain ⟨out,run,same⟩ := store_field n known len value index
  refine ⟨out,run,?_,by rw [same,WasmLink.read_encode]⟩
  rw [len,← WasmLink.encode_length r.field n,← same]
  simp [bytes]

#print axioms write_field
#print axioms store_field
#print axioms store_reads

end WasmField
