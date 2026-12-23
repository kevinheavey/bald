import Straight
import ElfI386

/-! Which i386 instructions stop using their GOT slot, and the relocation which then describes the field. -/
open Aeneas Aeneas.Std Result bald_elf_i386
namespace Got32Forms

set_option linter.unusedSimpArgs false

/-- The fields of a ModRM byte. -/
def mode (m : Nat) : Nat := m / 64
def reg (m : Nat) : Nat := m / 8 % 8
def rm (m : Nat) : Nat := m % 8

/-- A displacement alone, or one from a base register without an index. -/
def Absolute (m : Nat) : Prop := mode m = 0 ∧ rm m = 5
def Based (m : Nat) : Prop := mode m = 2 ∧ rm m ≠ 4

instance (m : Nat) : Decidable (Absolute m) := inferInstanceAs (Decidable (_ ∧ _))
instance (m : Nat) : Decidable (Based m) := inferInstanceAs (Decidable (_ ∧ _))

/-- `op r32, r/m32` for the eight ALU operations, `mov` and `test`. -/
def Loads (op : Nat) : Prop := op = 0x8b ∨ op = 0x85 ∨ op < 0x40 ∧ op % 8 = 3

instance (op : Nat) : Decidable (Loads op) := inferInstanceAs (Decidable (_ ∨ _))

/-- The form of the instruction with these two bytes. `fixed` tells that the target stays where it is relative to the code. -/
def form (op m : Nat) (pic moves : Bool) : Got32Use :=
  if ¬ (Based m ∨ Absolute m) then .Slot
  else if op = 0xff then
    if pic ∧ ¬ moves then .Slot else if reg m = 2 then .Call else if reg m = 4 then .Jump else .Slot
  else if pic ∧ moves then (if Based m ∧ op = 0x8b then .Lea else .Slot)
  else if Loads op then .Immediate else .Slot

private theorem byte (m : Std.U8) : ((m &&& 192#u8) = 128#u8 ↔ mode m.val = 2) ∧ ((m &&& 7#u8) = 4#u8 ↔ rm m.val = 4) ∧
    ((m &&& 199#u8) = 5#u8 ↔ Absolute m.val) := by
  obtain ⟨b⟩ := m
  have all : ∀ b : BitVec 8, ((b &&& 192#8) = 128#8 ↔ mode b.toNat = 2) ∧ ((b &&& 7#8) = 4#8 ↔ rm b.toNat = 4) ∧
      ((b &&& 199#8) = 5#8 ↔ Absolute b.toNat) := by decide +kernel
  simp only [UScalar.eq_equiv_bv_eq]
  exact all b

private theorem shifted (m : Std.U8) : ∃ s : Std.U8, m >>> 3#i32 = ok s ∧ Std.U8.wrapping_shr m (IScalar.hcast .U32 3#i32) = s ∧ (s &&& 7#u8).val = reg m.val := by
  refine ⟨⟨m.bv >>> 3⟩,Straight.shr m 3#i32 (by decide),rfl,?_⟩
  have all : ∀ b : BitVec 8, ((b >>> 3) &&& 7#8).toNat = reg b.toNat := by decide +kernel
  exact all m.bv

private theorem called (t : Std.U8) : (match t with
    | 2#uscalar => ok Got32Use.Call
    | 4#uscalar => ok Got32Use.Jump
    | _ => ok Got32Use.Slot) = ok (if t.val = 2 then Got32Use.Call else if t.val = 4 then Got32Use.Jump else Got32Use.Slot) := by
  by_cases t2 : t = 2#u8
  · subst t2; rfl
  by_cases t4 : t = 4#u8
  · subst t4; rfl
  have n2 : t.val ≠ 2 := fun h => t2 (UScalar.eq_of_val_eq h)
  have n4 : t.val ≠ 4 := fun h => t4 (UScalar.eq_of_val_eq h)
  simp only [n2,n4,ite_false]
  split <;> first | rfl | contradiction

private theorem member (op : Std.U8) : Loads op.val ↔ op = 139#u8 ∨ op = 3#u8 ∨ op = 11#u8 ∨ op = 19#u8 ∨ op = 27#u8 ∨ op = 35#u8 ∨ op = 43#u8 ∨
    op = 51#u8 ∨ op = 59#u8 ∨ op = 133#u8 := by
  obtain ⟨b⟩ := op
  have all : ∀ b : BitVec 8, Loads b.toNat ↔ b = 139#8 ∨ b = 3#8 ∨ b = 11#8 ∨ b = 19#8 ∨ b = 27#8 ∨ b = 35#8 ∨ b = 43#8 ∨ b = 51#8 ∨ b = 59#8 ∨ b = 133#8 := by
    decide +kernel
  simp only [UScalar.eq_equiv_bv_eq]
  exact all b

private theorem picked (op : Std.U8) (r : Result Got32Use) : (do
    let b ← match op with
      | 139#uscalar => ok true
      | 3#uscalar => ok true
      | 11#uscalar => ok true
      | 19#uscalar => ok true
      | 27#uscalar => ok true
      | 35#uscalar => ok true
      | 43#uscalar => ok true
      | 51#uscalar => ok true
      | 59#uscalar => ok true
      | 133#uscalar => ok true
      | _ => ok false
    if b then ok Got32Use.Immediate else r) = if Loads op.val then ok Got32Use.Immediate else r := by
  by_cases l : Loads op.val
  · rw [ite_eq_left l]
    have known := (member op).mp l
    split <;> first
      | (simp only [bind_ok,bind_tc_ok,ite_true]; done)
      | (exfalso; rcases known with h | h | h | h | h | h | h | h | h | h <;> contradiction)
  · rw [ite_eq_right l]
    obtain ⟨n0,n1,n2,n3,n4,n5,n6,n7,n8,n9⟩ : op ≠ 139#u8 ∧ op ≠ 3#u8 ∧ op ≠ 11#u8 ∧ op ≠ 19#u8 ∧ op ≠ 27#u8 ∧ op ≠ 35#u8 ∧ op ≠ 43#u8 ∧
        op ≠ 51#u8 ∧ op ≠ 59#u8 ∧ op ≠ 133#u8 := by
      simpa [not_or] using (member op).not.mp l
    split <;> first | contradiction | simp only [bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false]

/-- The relocation which describes the field once the instruction is rewritten. A jump, or a call padded with a suffix, starts one
byte earlier. -/
def described (use : Got32Use) (kind : Std.U32) (offset : Nat) (addend : Int) (suffix : Bool) : Nat × Nat × Int :=
  match use with
  | .Slot => (kind.val,offset,addend)
  | .Lea => (9,offset,addend)
  | .Immediate => (1,offset,addend)
  | .Call => (2,if suffix then offset - 1 else offset,-4)
  | .Jump => (2,offset - 1,-4)

theorem retained_exact (use : Got32Use) (kind : Std.U32) (offset : Std.U64) (addend : Std.I64) (suffix : Bool) (room : use ≠ .Slot → 2 ≤ offset.val) :
    ∃ r, Got32Use.retained use (kind,offset,addend) suffix = ok r ∧ (r.1.val,r.2.1.val,r.2.2.val) = described use kind offset.val addend.val suffix := by
  have r1 : (bald_elf_types.R_386_GOTOFF).val = 9 := by simp [bald_elf_types.R_386_GOTOFF]
  have r2 : (bald_elf_types.R_386_32).val = 1 := by simp [bald_elf_types.R_386_32]
  have r3 : (bald_elf_types.R_386_PC32).val = 2 := by simp [bald_elf_types.R_386_PC32]
  cases use with
  | Slot => exact ⟨_,rfl,rfl⟩
  | Lea => exact ⟨_,rfl,by simp [described,r1]⟩
  | Immediate => exact ⟨_,rfl,by simp [described,r2]⟩
  | Call =>
    have low := room (by simp)
    have flag : (core.convert.num.FromU64Bool.from suffix).val = if suffix then 1 else 0 := by cases suffix <;> rfl
    obtain ⟨z,sub,wsub,is⟩ := Straight.minus64 offset (core.convert.num.FromU64Bool.from suffix) (by rw [flag]; split <;> omega)
    refine ⟨(bald_elf_types.R_386_PC32,z,(-4)#i64),by simp only [Got32Use.retained,uncurry,lift,sub,wsub,bind_ok,bind_tc_ok],?_⟩
    simp only [described,r3,is,flag]
    cases suffix <;> rfl
  | Jump =>
    have low := room (by simp)
    obtain ⟨z,sub,wsub,is⟩ := Straight.minus64 offset 1#u64 (by change 1 ≤ offset.val; omega)
    refine ⟨(bald_elf_types.R_386_PC32,z,(-4)#i64),by simp only [Got32Use.retained,uncurry,lift,sub,wsub,bind_ok,bind_tc_ok],?_⟩
    simp only [described,r3,is]
    rfl

/-- For any section and relocation, the slot stays unless the relocation is GOT32X without an addend, on a field inside the section
after two bytes, and then the form is that of those bytes. The offset must fit the linker's own `usize`. -/
theorem use_exact (bytes : Slice Std.U8) (offset : Std.U64) (pic moves : Bool) (kind : Std.U32) (addend : Std.I64)
    (host : offset.val ≤ Std.Usize.max) :
    got32_use bytes offset (pic,moves) kind addend = ok (
      if h : kind.val = 43 ∧ addend.val = 0 ∧ 2 ≤ offset.val ∧ offset.val + 4 ≤ bytes.val.length then
        form (bytes.val[offset.val - 2]'(by omega)).val (bytes.val[offset.val - 1]'(by omega)).val pic moves
      else .Slot) := by
  have kinds : (bald_elf_types.R_386_GOT32X).val = 43 := by simp [bald_elf_types.R_386_GOT32X]
  have kindly : kind = bald_elf_types.R_386_GOT32X ↔ kind.val = 43 := by
    rw [← kinds]; exact ⟨fun h => by rw [h],fun h => UScalar.eq_of_val_eq h⟩
  have none_ : addend = 0#i64 ↔ addend.val = 0 := ⟨fun h => by rw [h]; rfl,fun h => IScalar.eq_of_val_eq h⟩
  have cast : (UScalar.cast .Usize offset : Std.Usize).val = offset.val := UScalar.cast_val_mod_pow_of_inBounds_eq .Usize offset (by have := host; scalar_tac)
  have cap : bytes.val.length ≤ Std.Usize.max := bytes.property
  rw [got32_use]
  by_cases k : kind.val = 43
  swap
  · rw [dite_eq_right (fun h => k h.1)]
    simp only [uncurry,bne_iff_ne,ne_eq,kindly,k,not_false_iff,ite_true]
  by_cases a : addend.val = 0
  swap
  · rw [dite_eq_right (fun h => a h.2.1)]
    simp only [uncurry,bne_iff_ne,ne_eq,kindly,k,none_,a,not_true,not_false_iff,ite_true,ite_false]
  simp only [uncurry,bne_iff_ne,ne_eq,kindly,k,none_,a,not_true,ite_false,ite_true,lift,bind_ok,bind_tc_ok]
  generalize UScalar.cast .Usize offset = off at cast
  have down := Usize.checked_sub_bv_spec off 2#usize
  have two : (2#usize).val = 2 := rfl
  cases d : Usize.checked_sub off 2#usize with
  | none =>
    rw [d] at down
    simp only [two,cast] at down
    rw [dite_eq_right (fun h => by omega)]
  | some start =>
    rw [d] at down
    simp only [two,cast] at down
    have iss : start.val = offset.val - 2 := by omega
    simp only
    by_cases r : offset.val ≤ bytes.val.length
    swap
    · have get : core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bytes ⟨start,off⟩ = ok none :=
        ite_eq_right (fun h => r (by have : off.val ≤ bytes.val.length := h.2; omega))
      rw [dite_eq_right (fun h => by omega)]
      simp only [get,bind_ok,bind_tc_ok]
    obtain ⟨insn,get,isi⟩ : ∃ insn : Slice Std.U8, core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bytes ⟨start,off⟩ = ok (some insn) ∧
        insn.val = bytes.val.slice start.val off.val :=
      ⟨_,ite_eq_left ⟨show start.val ≤ off.val by omega,show off.val ≤ bytes.val.length by omega⟩,Slice.from_val _ _⟩
    simp only [get,bind_ok,bind_tc_ok]
    have up := Usize.checked_add_bv_spec off 4#usize
    have four : (4#usize).val = 4 := rfl
    have past : core.option.Option.is_none_or got32_use.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeBool (Usize.checked_add off 4#usize) bytes =
        ok (decide (¬ offset.val + 4 ≤ bytes.val.length)) := by
      cases u : Usize.checked_add off 4#usize with
      | none =>
        rw [u] at up
        simp only [four,cast] at up
        exact congrArg ok (decide_eq_true (by omega)).symm
      | some z =>
        rw [u] at up
        simp only [four,cast] at up
        refine congrArg ok (decide_eq_decide.mpr ?_)
        change bytes.val.length < z.val ↔ _
        omega
    simp only [past,bind_ok,bind_tc_ok]
    by_cases room : offset.val + 4 ≤ bytes.val.length
    swap
    · rw [dite_eq_right (fun h => room h.2.2.2)]
      simp only [room,not_false_iff,decide_true,ite_true]
    have all : True ∧ True ∧ 2 ≤ offset.val ∧ offset.val + 4 ≤ bytes.val.length := ⟨trivial,trivial,by omega,room⟩
    rw [dite_eq_left all]
    have at_ (i : Nat) (h : i < 2) : insn.val[i]? = some (bytes.val[offset.val - 2 + i]'(by omega)) := by
      rw [isi,List.slice,List.getElem?_take_of_lt (by omega),List.getElem?_drop,List.getElem?_eq_getElem (by omega)]
      simp only [iss]
    have first : Slice.index_usize insn 0#usize = ok (bytes.val[offset.val - 2]'(by omega)) := by
      have := at_ 0 (by omega); simp [Slice.index_usize,this]
    have second : Slice.index_usize insn 1#usize = ok (bytes.val[offset.val - 1]'(by omega)) := by
      have := at_ 1 (by omega)
      have same : offset.val - 2 + 1 = offset.val - 1 := by omega
      simp only [same] at this
      simp [Slice.index_usize,this]
    simp only [first,second,room,not_true,decide_false,Bool.false_eq_true,ite_false,bind_ok,bind_tc_ok]
    generalize bytes.val[offset.val - 2]'(by omega) = op
    generalize bytes.val[offset.val - 1]'(by omega) = m
    obtain ⟨b1,b2,b3⟩ := byte m
    obtain ⟨s,shr,wshr,isr⟩ := shifted m
    have calls : op = 255#u8 ↔ op.val = 255 := ⟨fun h => by rw [h]; rfl,fun h => UScalar.eq_of_val_eq h⟩
    have moves_ : op = 139#u8 ↔ op.val = 139 := ⟨fun h => by rw [h]; rfl,fun h => UScalar.eq_of_val_eq h⟩
    have based : (if (m &&& 192#u8) = 128#u8 then ok ((m &&& 7#u8) != 4#u8) else ok false) = ok (decide (Based m.val)) := by
      by_cases h1 : mode m.val = 2 <;> by_cases h2 : rm m.val = 4 <;> 
        simp only [b1,h1,Based,true_and,false_and,ite_true,ite_false,decide_false,bne,beq_eq_decide,decide_eq_decide.mpr b2,h2,not_true,not_false_iff,
          ne_eq,decide_true,Bool.not_true,Bool.not_false]
    simp only [based,bind_ok,bind_tc_ok,b3,calls,moves_,shr,wshr,form,decide_eq_true_eq]
    clear * - isr
    by_cases fits : Based m.val ∨ Absolute m.val
    swap
    · obtain ⟨nb,na⟩ := not_or.mp fits
      simp only [nb,na,or_self,not_false_iff,ite_true,ite_false]
    rw [← isr]
    generalize s &&& 7#u8 = t
    by_cases c : op.val = 255
    · cases pic <;> cases moves <;> by_cases B : Based m.val <;> by_cases A : Absolute m.val <;>
        simp only [B,A,c,or_true,true_or,or_self,not_true,not_false_iff,Bool.false_eq_true,true_and,and_true,false_and,and_false,ite_true,ite_false] <;>
        first
          | (exfalso; rcases fits with h | h <;> contradiction)
          | exact called t
    · cases pic <;> cases moves <;> by_cases B : Based m.val <;> by_cases A : Absolute m.val <;>
        simp only [B,A,c,or_true,true_or,or_self,not_true,not_false_iff,Bool.false_eq_true,true_and,and_true,false_and,and_false,ite_true,ite_false] <;>
        first
          | (exfalso; rcases fits with h | h <;> contradiction)
          | (split <;> rfl)
          | (refine (picked op _).trans ?_
             split <;> first
               | rfl
               | (split
                  · exact absurd (Or.inl ‹_›) ‹¬Loads op.val›
                  · rfl))

/-- The field is relative to a base register unless its ModRM byte is an absolute displacement. -/
theorem base_exact (bytes : Slice Std.U8) (offset : Std.U64) (inside : 1 ≤ offset.val) (room : offset.val ≤ bytes.val.length) :
    got32_has_base bytes offset = ok (decide ¬ Absolute (bytes.val[offset.val - 1]'(by omega)).val) := by
  have cast : (UScalar.cast .Usize offset : Std.Usize).val = offset.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq .Usize offset (by have : offset.val ≤ Std.Usize.max := room.trans bytes.property; scalar_tac)
  have down := Usize.checked_sub_bv_spec (UScalar.cast .Usize offset) 1#usize
  have one : (1#usize).val = 1 := rfl
  cases d : Usize.checked_sub (UScalar.cast .Usize offset) 1#usize with
  | none => rw [d] at down; simp only [one,cast] at down; omega
  | some at_ =>
    rw [d] at down
    simp only [one,cast] at down
    have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U8) bytes at_ = ok (some (bytes.val[offset.val - 1]'(by omega))) := by
      have : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U8) bytes at_ = ok bytes.val[at_.val]? := rfl
      rw [this,show at_.val = offset.val - 1 by omega,List.getElem?_eq_getElem (by omega)]
    simp only [got32_has_base,lift,bind_ok,bind_tc_ok,d,get,core.option.Option.is_none_or,
      got32_has_base.closure.Insts.CoreOpsFunctionFnOnceTupleShared1U8Bool.call_once,core.ops.bit.BitAndSharedU8.bitand]
    refine congrArg ok ?_
    rw [bne,beq_eq_decide,decide_eq_decide.mpr (byte _).2.2,← decide_not]

#print axioms use_exact
#print axioms base_exact
#print axioms retained_exact

end Got32Forms
