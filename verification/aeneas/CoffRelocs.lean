import CoffRecords
import LinkFields
import PeLinkReadProof

/-! Bald finds the relocations of a section where the Lean linker does. -/
open Aeneas Aeneas.Std Result bald_coff bald_coff_types
open Stub (field unsigned)
open LinkBytes (bytes)
open Relr.Elf (number)
open CoffRecords (record_at u32_at u16_at)
namespace CoffRelocs
set_option linter.unusedSimpArgs false

/-- The fields of a header about relocations, as the file has them at `p`. -/
structure Headed (data : Slice Std.U8) (p : Nat) (s : SectionHeader) : Prop where
  pointer : s.pointer_to_relocations.val = number (bytes data.val) (p+24) 4
  count : s.number_of_relocations.val = number (bytes data.val) (p+32) 2
  flags : s.characteristics.val = number (bytes data.val) (p+36) 4

/-- A checked table of the file. -/
theorem table_at {N : Std.Usize} (d : Slice Std.U8) (off n : Std.Usize) (pos : N.val ≠ 0) (room : off.val+n.val*N.val ≤ d.val.length) :
    ∃ t, bald_binary_read.FixedRecordTable.new N d off n = ok (some t) ∧ t.bytes.val = field d.val off.val (n.val*N.val) := by
  have top : d.val.length ≤ Std.Usize.max := d.property
  obtain ⟨w,mul,wv⟩ : ∃ z : Std.Usize, Usize.checked_mul n N = some z ∧ z.val = n.val*N.val := by
    have spec := Usize.checked_mul_bv_spec n N
    cases e : Usize.checked_mul n N with
    | none => rw [e] at spec; simp at spec; scalar_tac
    | some z => rw [e] at spec; simp at spec; exact ⟨z,rfl,spec.2.1⟩
  obtain ⟨z,sum,is⟩ : ∃ z : Std.Usize, Usize.checked_add off w = some z ∧ z.val = off.val+w.val := by
    have spec := Usize.checked_add_bv_spec off w
    cases e : Usize.checked_add off w with
    | none => rw [e] at spec; simp at spec; scalar_tac
    | some z => rw [e] at spec; simp at spec; exact ⟨z,rfl,spec.2.1⟩
  obtain ⟨s,cut,val⟩ := Stub.middle d off z (by omega) (by omega)
  refine ⟨⟨s,n⟩,?_,by rw [val,is,wv]; simp [field]⟩
  have no : N ≠ 0#usize := fun e => pos (by rw [e]; rfl)
  have keep : z.val ≤ d.val.length := by omega
  unfold bald_binary_read.FixedRecordTable.new bald_binary_read.array_end bald_binary_read.range_end
  simp [no,mul,lift,sum,core.option.Option.filter,bald_binary_read.range_end.closure.Insts.CoreOpsFunctionFnOnceTupleShared2UsizeBool.call_once,keep,
    core.option.Try.branch,core.slice.index.Slice.index,cut]

/-- **The table that Bald reads has the relocations that the Lean linker finds,** after a first record that only counts them if there are many. -/
theorem parse_exact {data : Slice Std.U8} {p first n : Nat} {s : SectionHeader} (h : Headed data p s)
    (read : PeLink.relocations (bytes data.val) p (number (bytes data.val) (p+36) 4) = .ok (first,n)) (room : n = 0 ∨ first ≠ 0 ∧ first+10*n ≤ data.val.length) :
    ∃ t, RelocationTable.parse data s = ok (.Ok t) ∧ t.first_real.val ≤ 1 ∧ 10*t.first_real.val ≤ t.bytes.val.length ∧ t.bytes.val.drop (10*t.first_real.val) = field data.val first (10*n) := by
  have width : UScalarTy.U32.numBits ≤ UScalarTy.Usize.numBits := by have := System.Platform.numBits_eq; simp [UScalarTy.numBits]
  have wide (x : Std.U32) : (UScalar.cast .Usize x : Std.Usize).val = x.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le x.bv.isLt (Nat.pow_le_pow_right (by decide) width))
  have many : (s.characteristics &&& IMAGE_SCN_LNK_NRELOC_OVFL != 0#u32) = PeLink.hasFlag (number (bytes data.val) (p+36) 4) 0x1000000 := by
    unfold PeLink.hasFlag
    rw [← h.flags,Bool.eq_iff_iff,bne_iff_ne,bne_iff_ne]
    have : (s.characteristics &&& IMAGE_SCN_LNK_NRELOC_OVFL).val = s.characteristics.val &&& 0x1000000 := by
      rw [UScalar.val_and]; simp [IMAGE_SCN_LNK_NRELOC_OVFL]
    rw [← this]
    exact not_congr ⟨fun e => by rw [e]; rfl,fun e => UScalar.eq_of_val_eq e⟩
  unfold PeLink.relocations at read
  obtain ⟨start,hs,read⟩ := CoreLink.bind_ok.mp read
  obtain ⟨count,hc,read⟩ := CoreLink.bind_ok.mp read
  have sv : s.pointer_to_relocations.val = start := by rw [h.pointer,(PeLink.field_ok hs).2]
  have cv : s.number_of_relocations.val = count := by rw [h.count,(PeLink.field_ok hc).2]
  rw [← many] at read
  cases ext : (s.characteristics &&& IMAGE_SCN_LNK_NRELOC_OVFL != 0#u32) with
  | false =>
    rw [ext] at read
    simp only [Bool.false_eq_true,ite_false] at read
    cases read
    unfold RelocationTable.parse
    by_cases none_ : s.number_of_relocations = 0#u16
    · have : n = 0 := by rw [← cv,none_]; rfl
      subst this
      refine ⟨⟨(Std.Array.empty Std.U8).to_slice,0#u8⟩,?_,by simp,by simp,by simp [field]⟩
      simp only [lift,bind_ok,bind_tc_ok,ext,Bool.false_eq_true,ite_false,none_,ite_true,RelocationTable.empty]
    · have some_ : n ≠ 0 := fun e => none_ (UScalar.eq_of_val_eq (by rw [cv,e]; rfl))
      have at_ : ¬ s.pointer_to_relocations = 0#u32 := fun e => (room.resolve_left some_).1 (by rw [← sv,e]; rfl)
      have rooms := (room.resolve_left some_).2
      have num : (UScalar.cast .Usize (core.convert.num.FromU32U16.from s.number_of_relocations) : Std.Usize).val = n := by
        rw [wide]; simpa using cv
      obtain ⟨t,run,is⟩ := table_at (N := 10#usize) data (UScalar.cast .Usize s.pointer_to_relocations)
        (UScalar.cast .Usize (core.convert.num.FromU32U16.from s.number_of_relocations)) (by decide)
        (by rw [wide,num,sv]; simp only [UScalar.ofNatCore_val_eq]; omega)
      refine ⟨⟨t.bytes,0#u8⟩,?_,by simp,by simp,?_⟩
      · simp only [lift,bind_ok,bind_tc_ok,ext,Bool.false_eq_true,ite_false,none_,at_,run,core.option.Option.ok_or,
          core.result.Result.Insts.CoreOpsTry.branch,bald_binary_read.FixedRecordTable.impl.bytes]
      · rw [wide,num,sv] at is
        simp only [UScalar.ofNatCore_val_eq] at is
        simp [is,Nat.mul_comm]
  | true =>
    rw [ext] at read
    simp only [ite_true] at read
    obtain ⟨_,full,read⟩ := CoreLink.bind_ok.mp read
    obtain ⟨all,ha,read⟩ := CoreLink.bind_ok.mp read
    obtain ⟨_,big,read⟩ := CoreLink.bind_ok.mp read
    cases read
    obtain ⟨in_,av⟩ := PeLink.field_ok ha
    have full : count = 0xffff ∧ start ≠ 0 := Decidable.byContradiction fun no => by
      have : (count == 0xffff && start != 0) = false := by
        cases e : (count == 0xffff && start != 0) with
        | false => rfl
        | true => exact absurd (by simpa using e) no
      simp [CoreLink.require,this] at full
    obtain ⟨full,off⟩ := full
    have big : 0xffff < all := Decidable.byContradiction fun no => by simp [CoreLink.require,no] at big
    have at_ : ¬ s.pointer_to_relocations = 0#u32 := fun e => off (by rw [← sv,e]; rfl)
    have maxed : (s.number_of_relocations != core.num.U16.MAX) = false := by
      have : s.number_of_relocations = core.num.U16.MAX := UScalar.eq_of_val_eq (by rw [cv,full]; rfl)
      rw [this]; simp
    have some_ : ¬ s.number_of_relocations = 0#u16 := fun e => by rw [e] at cv; simp at cv; omega
    have rooms := (room.resolve_left (by omega)).2
    obtain ⟨r,found,rb⟩ := record_at (N := 10#usize) data (UScalar.cast .Usize s.pointer_to_relocations)
      (by rw [wide,sv]; simp only [UScalar.ofNatCore_val_eq]; omega)
    obtain ⟨v,num,vv⟩ := u32_at rb 0#usize (by decide) (by decide)
    have vv : v.val = all := by rw [vv,wide,sv,av]; rfl
    obtain ⟨t,run,is⟩ := table_at (N := 10#usize) data (UScalar.cast .Usize s.pointer_to_relocations) (UScalar.cast .Usize v) (by decide)
      (by rw [wide,wide,sv,vv]; simp only [UScalar.ofNatCore_val_eq]; omega)
    have more : ¬ v ≤ UScalar.cast .U32 core.num.U16.MAX := by
      intro le
      have : v.val ≤ (UScalar.cast .U32 core.num.U16.MAX : Std.U32).val := le
      rw [vv] at this
      have m : (UScalar.cast .U32 core.num.U16.MAX : Std.U32).val = 65535 := by rfl
      omega
    unfold RelocationTable.parse
    refine ⟨⟨t.bytes,1#u8⟩,?_,by simp,?_,?_⟩
    · simp only [lift,bind_ok,bind_tc_ok,ext,Bool.false_eq_true,ite_false,ite_true,some_,at_,maxed,found,num,more,run,core.option.Option.ok_or,
        core.result.Result.Insts.CoreOpsTry.branch,bald_binary_read.FixedRecordTable.impl.bytes]
    · rw [wide,wide,sv,vv] at is
      simp only [UScalar.ofNatCore_val_eq] at is
      show 10*1 ≤ t.bytes.val.length
      rw [is,field,List.length_take,List.length_drop]; omega
    · rw [wide,wide,sv,vv] at is
      simp only [UScalar.ofNatCore_val_eq] at is
      simp only [UScalar.ofNatCore_val_eq,is,field,List.drop_take,List.drop_drop]
      congr 1
      omega

#print axioms parse_exact
end CoffRelocs
