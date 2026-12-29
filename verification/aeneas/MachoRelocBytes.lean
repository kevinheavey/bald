import LinkFields
import WideInts
import MachoReloc

/-! The field of a Mach-O relocation: a refused one changes nothing, and a
new value is what the reference's `Patch.put` stores. -/
open Aeneas Aeneas.Std Result
open bald_macho_reloc hiding Site
open bald_macho_reloc_field LinkBytes
namespace MachoRelocBytes

/-- The number in `n` bytes from `p`, as the reference's `CoreLink.field` reads it. -/
def word (l : List Std.U8) (p n : Nat) : Nat := Stub.unsigned (Stub.field l p n)

/-- `b` is `a` with the number `v` in the `n` bytes from `p`. -/
def Stored (a b : Slice Std.U8) (p n v : Nat) : Prop :=
  CoreLink.Patch.put (bytes a.val) p (CoreLink.putFixed n v) = .ok (bytes b.val)

theorem read {l : List Std.U8} {p n : Nat} (room : p + n ≤ l.length) :
    CoreLink.field (bytes l) p n = .ok (word l p n) := LinkFields.field_unsigned l p n room

theorem unread {l : List Std.U8} {p n : Nat} (room : ¬p + n ≤ l.length) :
    ∃ e, CoreLink.field (bytes l) p n = .error e := by
  simp only [CoreLink.field,bytes_size,room,ite_false]
  exact ⟨_,rfl⟩

theorem word_lt (l : List Std.U8) (p n : Nat) : word l p n < 256 ^ n := by
  have bound : ∀ m : List Std.U8, Stub.unsigned m < 256 ^ m.length := by
    intro m
    induction m with
    | nil => simp [Stub.unsigned]
    | cons b m ih =>
      have : b.val < 256 := b.hBounds
      simp only [Stub.unsigned,List.length_cons,Nat.pow_succ]; omega
  exact (bound _).trans_le (Nat.pow_le_pow_right (by decide) (by simp [Stub.field]))

variable (E : Type)

theorem inside (N : Std.Usize) {n : Nat} (is : N.val = n) (out : Slice Std.U8) (p : Std.Usize)
    (room : p.val + n ≤ out.val.length) :
    ∃ a back, field E N out p = ok (.Ok a,back) ∧ Stub.unsigned a.val = word out.val p.val n ∧
      back (.Ok a) = out ∧ ∀ b, Stored out (back (.Ok b)) p.val n (Stub.unsigned b.val) := by
  subst is
  have small : N.val ≤ (out.drop p).val.length := by simp; omega
  have start : p ≤ out.length := by simp only [Slice.length]; omega
  refine ⟨_,_,by
    simp only [field,core.slice.Slice.get_mut,core.slice.index.SliceIndexRangeFromUsizeSlice.get_mut,
      core.slice.Slice.first_chunk_mut,start,small,bind_ok,uncurry,↓reduceIte,↓reduceDIte]; rfl,?_,?_,?_⟩
  · simp [word,Stub.field]
  · apply Slice.ext
    simp
  · intro b
    have nb : b.val.length = N.val := by simp
    have shape : ∀ s : Slice Std.U8, s.val = out.val.setSlice! p.val b.val → Stored out s p.val N.val (Stub.unsigned b.val) := by
      intro s is
      have := LinkFields.patched out.val b.val p.val (by omega)
      rw [LinkFields.fixed b.val,nb] at this
      rw [Stored,this,is]
    apply shape
    have fits : N.val + (out.val.length - (p.val + N.val)) = out.val.length - p.val := by omega
    have all : min N.val (out.val.length - p.val) = N.val := by omega
    have whole : List.take N.val b.val = b.val := List.take_of_length_le (by omega)
    simp [List.setSlice!,fits,all,whole]

theorem outside (N : Std.Usize) {n : Nat} (is : N.val = n) (out : Slice Std.U8) (p : Std.Usize)
    (room : ¬p.val + n ≤ out.val.length) :
    ∃ back, field E N out p = ok (.Err (.Outside N),back) ∧ ∀ r, back r = out := by
  subst is
  by_cases start : p ≤ out.length
  · have small : ¬N.val ≤ (out.drop p).val.length := by
      have : p.val ≤ out.val.length := start
      simp; omega
    refine ⟨_,by
      simp only [field,core.slice.Slice.get_mut,core.slice.index.SliceIndexRangeFromUsizeSlice.get_mut,
        core.slice.Slice.first_chunk_mut,start,small,bind_ok,uncurry,↓reduceIte,↓reduceDIte]; rfl,?_⟩
    intro r
    apply Slice.ext
    simp
  · refine ⟨_,by
      simp only [field,core.slice.Slice.get_mut,core.slice.index.SliceIndexRangeFromUsizeSlice.get_mut,
        start,bind_ok,uncurry,↓reduceIte]; rfl,?_⟩
    intro r
    rfl

/-! Numbers and their bytes -/

private theorem small {n : Nat} (l : List Std.U8) (len : l.length = n) : Stub.unsigned l < 256 ^ n := by
  have := word_lt l 0 n
  rwa [word,Stub.field,List.drop_zero,List.take_of_length_le (by omega)] at this

private theorem natCast {m n : Nat} (h : m = n) (x : BitVec m) : (x.cast h).toNat = x.toNat := by
  subst n; rfl

theorem fromI32 (a : Std.Array Std.U8 4#usize) :
    (core.num.I32.from_le_bytes a).val = (BitVec.ofNat 32 (Stub.unsigned a.val)).toInt := by
  change ((BitVec.fromLEBytes (a.val.map Std.U8.bv)).cast (by simp) : BitVec 32).toInt = _
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [natCast,Stub.little,BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt (small (n := 4) a.val (by simp))).symm

theorem fromI64 (a : Std.Array Std.U8 8#usize) :
    (core.num.I64.from_le_bytes a).val = (BitVec.ofNat 64 (Stub.unsigned a.val)).toInt := by
  change ((BitVec.fromLEBytes (a.val.map Std.U8.bv)).cast (by simp) : BitVec 64).toInt = _
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [natCast,Stub.little,BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt (small (n := 8) a.val (by simp))).symm

/-- Cutting an integer keeps its low bits. -/
theorem cut32 (v : Std.I128) : (IScalar.hcast .U32 v).val = (BitVec.ofInt 32 v.val).toNat := by
  change (v.bv.signExtend 32).toNat = (BitVec.ofInt 32 v.bv.toInt).toNat
  rfl

theorem cut64 (v : Std.I128) : (IScalar.hcast .U64 v).val = (BitVec.ofInt 64 v.val).toNat := by
  change (v.bv.signExtend 64).toNat = (BitVec.ofInt 64 v.bv.toInt).toNat
  rfl

end MachoRelocBytes
