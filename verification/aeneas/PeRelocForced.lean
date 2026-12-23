import PeRelocApply

/-! Fields that are cut to 32 bits. Each holds the low bits of the number that
the reference's rule asks for, whether or not that number fits. -/
open Aeneas Aeneas.Std Result bald_pe_reloc_field bald_pe_reloc_field.bald_pe_output_field
open PeLink PeLink.Reloc PeField PeRelocRule PeRelocApply
namespace PeRelocForced
-- Each rewrite below is used in only one of the two overflow modes.
set_option linter.unusedSimpArgs false

/-- The reference's formula in a 32-bit field that accepts every number. -/
def cut (f : Formula) : Rule := ⟨f,.bytes 4 .wrap⟩

theorem to_null (i : RelocInput) (extra : Std.U16) : ∃ v, forced.to_null i extra = ok v ∧
    (2 ^ 32 : Int) ∣ v.val - (-(i.image_base.val : Int) - i.site_rva.val - 4 - extra.val) := by
  have small : extra.bv.toNat < 2 ^ 16 := extra.bv.isLt
  have small : extra.val < 2 ^ 16 := small
  have e : (core.convert.num.FromU64U16.from extra).val = extra.val := by simp
  obtain ⟨z,run,vz⟩ := Straight.result (UScalar.add_spec (x := 4#u64) (y := core.convert.num.FromU64U16.from extra) (by
    rw [e]; scalar_tac))
  rw [e] at vz
  change z.val = 4 + extra.val at vz
  have wraps : Std.U64.wrapping_add 4#u64 (core.convert.num.FromU64U16.from extra) = z := by
    have := UScalar.add_equiv 4#u64 (core.convert.num.FromU64U16.from extra)
    rw [run] at this
    exact ((UScalar.eq_equiv_bv_eq _ _).mpr this.2.2).symm
  refine ⟨_,by simp only [forced.to_null,lift,bind_ok,bind_tc_ok,run,wraps]; rfl,?_⟩
  rw [sub_mod,sub_mod,sub_mod,vz]
  have : (0#u64).val = 0 := rfl
  rw [this]
  omega

section
variable (i : RelocInput) (fixed : i.target_absolute = true) (zero : i.target_rva.val = 0)
include fixed zero

theorem target_null : PeRelocApply.target i = Target.mk (-(i.image_base.val : Int)) true none (i.target_section_number.map (·.val)) := by
  simp [PeRelocApply.target,fixed,zero,extend]

theorem null_rule (k : Nat) (v : Std.U64) (h : (2 ^ 32 : Int) ∣ v.val - (-(i.image_base.val : Int) - i.site_rva.val - 4 - k))
    (w : Nat) : some (low 32 (w + v.val)) = new (cut (.relative (4 + k))) (place i) (PeRelocApply.target i) w := by
  rw [target_null i fixed zero]
  refine wrapped (n := 4) (u := -(i.image_base.val : Int) - (i.site_rva.val + (4 + k : Nat))) ?_ ?_
  · change Except.ok _ = Except.ok _
    congr 1; simp only [place]; omega
  · change (2 ^ 32 : Int) ∣ _; omega

theorem rva_null_rule (w : Nat) : some (low 32 (w + (core.num.U64.wrapping_sub 0#u64 i.image_base).val)) =
    new (cut .offset) (place i) (PeRelocApply.target i) w := by
  rw [target_null i fixed zero]
  refine wrapped (n := 4) (u := -(i.image_base.val : Int)) rfl ?_
  rw [sub_mod]
  change (2 ^ 32 : Int) ∣ _ + ((0 : Nat) - _) % 2 ^ 64 - _
  omega
end

/-- Only a direct call or jump to absolute zero is one. -/
theorem null_call (file : Slice Std.U8) (i : RelocInput) : forced.null_call file i = ok (decide (
    i.target_absolute = true ∧ i.target_rva.val = 0 ∧ i.machine.val = 0x8664 ∧ i.rtype.val = 4 ∧ 0 < i.field.val ∧
    ∃ b, file.val[i.field.val - 1]? = some b ∧ (b.val = 0xe8 ∨ b.val = 0xe9))) := by
  unfold forced.null_call
  simp only [bald_coff_types.IMAGE_FILE_MACHINE_AMD64,bald_coff_types.IMAGE_REL_AMD64_REL32]
  by_cases fixed : i.target_absolute = true
  swap
  · rw [ite_eq_right fixed]; simp [fixed]
  by_cases zero : i.target_rva = 0#u64
  swap
  · have : ¬i.target_rva.val = 0 := fun h => zero (UScalar.eq_of_val_eq h)
    simp [fixed,zero,this]
  by_cases m : i.machine = 34404#u16
  swap
  · have : ¬i.machine.val = 0x8664 := fun h => m (type_is _ _ h)
    simp [fixed,zero,m,this]
  by_cases t : i.rtype = 4#u16
  swap
  · have : ¬i.rtype.val = 4 := fun h => t (type_is _ _ h)
    simp [fixed,zero,m,t,this]
  by_cases start : i.field = 0#usize
  · simp [fixed,zero,m,t,start]
  have pos : 0 < i.field.val := by
    have : ¬i.field.val = 0 := fun h => start (UScalar.eq_of_val_eq h)
    omega
  obtain ⟨p,run,vp,_⟩ := Straight.result (UScalar.sub_spec (x := i.field) (y := 1#usize) (by scalar_tac))
  have wraps : Std.Usize.wrapping_sub i.field 1#usize = p := by
    have := UScalar.sub_equiv i.field 1#usize
    rw [run] at this
    exact ((UScalar.eq_equiv_bv_eq _ _).mpr this.2.2).symm
  have vp : p.val = i.field.val - 1 := by scalar_tac
  simp only [fixed,zero,m,t,start,run,wraps,lift,bind_ok,bind_tc_ok,core.slice.Slice.get,
    core.slice.index.SliceIndexUsizeSlice,core.slice.index.Usize.get,bne_self_eq_false,Bool.false_eq_true,ite_true,ite_false]
  rw [show file[p]? = file.val[i.field.val - 1]? by rw [← vp]; rfl]
  cases file.val[i.field.val - 1]? with
  | none => simp
  | some b =>
    have e8 : b = 232#u8 ↔ b.val = 0xe8 := UScalar.eq_equiv b 232#u8
    have e9 : b = 233#u8 ↔ b.val = 0xe9 := UScalar.eq_equiv b 233#u8
    by_cases x : b.val = 0xe8 <;> simp [e8,e9,x,pos]

theorem write_null_call (file : Slice Std.U8) (i : RelocInput) (fixed : i.target_absolute = true)
    (zero : i.target_rva.val = 0) : ∃ r after, forced.write_null_call file i = ok (r,after) ∧
      Edited file after i.field.val 4 r (new (cut (.relative 4)) (place i) (PeRelocApply.target i)) := by
  obtain ⟨v,run,h⟩ := to_null i 0#u16
  obtain ⟨r,after,write,e⟩ := PeRelocData.add32 file i.field v
  exact ⟨r,after,by simp only [forced.write_null_call,run,bind_ok,bind_tc_ok,write],
    edited e (null_rule i fixed zero 0 v h)⟩

/-- The fields that `/force:unresolved` cuts. -/
def unresolved (i : RelocInput) : Option Formula :=
  if i.target_absolute = true ∧ i.target_rva.val = 0 then
    if i.machine.val = 0x8664 then
      if i.rtype.val = 3 then some .offset
      else if 4 ≤ i.rtype.val ∧ i.rtype.val ≤ 9 then some (.relative i.rtype.val)
      else none
    else if i.machine.val = 0xaa64 then
      if i.rtype.val = 2 then some .offset
      else if i.rtype.val = 17 then some (.relative 4)
      else none
    else none
  else none

def Cut (run : Result (core.result.Result Bool Failure × Slice Std.U8)) (f : Option Formula) (i : RelocInput)
    (file : Slice Std.U8) : Prop :=
  match f with
  | none => run = ok (.Ok false,file)
  | some f => ∃ (r : core.result.Result Unit Failure) (after : Slice Std.U8),
      run = ok (match r with | .Ok _ => .Ok true | .Err e => .Err e,after) ∧
      Edited file after i.field.val 4 r (new (cut f) (place i) (PeRelocApply.target i))

theorem apply_unresolved (file : Slice Std.U8) (i : RelocInput) :
    Cut (forced.apply_unresolved file i) (unresolved i) i file := by
  have run : ∀ (v : Std.U64) (f : Formula),
      (∀ w : Nat, some (low 32 (w + v.val)) = new (cut f) (place i) (PeRelocApply.target i) w) →
      Cut (do
        let (r,file1) ← add32 file i.field v
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue _ => ok (core.result.Result.Ok true,file1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Bool (core.convert.FromSame Failure) residual
          ok (r1,file1)) (some f) i file := by
    intro v f h
    obtain ⟨r,after,write,e⟩ := PeRelocData.add32 file i.field v
    refine ⟨r,after,?_,edited e h⟩
    cases r <;> follow [write]
  unfold forced.apply_unresolved
  simp only [bald_coff_types.IMAGE_FILE_MACHINE_AMD64,bald_coff_types.IMAGE_FILE_MACHINE_ARM64,
    bald_coff_types.IMAGE_REL_AMD64_REL32]
  by_cases fixed : i.target_absolute = true
  swap
  · rw [ite_eq_right fixed,unresolved,ite_eq_right (fun h : _ ∧ _ => fixed h.1)]; rfl
  by_cases zero : i.target_rva = 0#u64
  swap
  · have : ¬i.target_rva.val = 0 := fun h => zero (UScalar.eq_of_val_eq h)
    rw [unresolved,ite_eq_right (fun h : _ ∧ _ => this h.2)]; simp only [fixed,zero,ite_true,bne_iff_ne,ne_eq,not_false_eq_true]; rfl
  have zero' : i.target_rva.val = 0 := by rw [zero]; rfl
  rw [ite_eq_left fixed,ite_eq_right (by simp [zero]),unresolved,ite_eq_left (show i.target_absolute = true ∧ i.target_rva.val = 0 from ⟨fixed,zero'⟩)]
  by_cases m : i.machine = 34404#u16
  · have m' : i.machine.val = 0x8664 := by rw [m]; rfl
    rw [ite_eq_left m,ite_eq_left m']
    split
    · rename_i t
      have t' : i.rtype.val = 3 := by rw [t]; rfl
      rw [ite_eq_left t']
      have r := run _ _ (rva_null_rule i fixed zero')
      simp only [lift,bind_ok,bind_tc_ok]
      exact r
    · rename_i t
      have t' : ¬i.rtype.val = 3 := fun h => t (type_is _ _ h)
      rw [ite_eq_right t']
      by_cases lo : 4#u16 ≤ i.rtype
      swap
      · have lo' : ¬4 ≤ i.rtype.val := lo
        rw [ite_eq_right lo,ite_eq_right (fun h : _ ∧ _ => lo' h.1)]; rfl
      have lo' : 4 ≤ i.rtype.val := lo
      by_cases hi : i.rtype ≤ 9#u16
      swap
      · have hi' : ¬i.rtype.val ≤ 9 := hi
        rw [ite_eq_left lo,ite_eq_right hi,ite_eq_right (fun h : _ ∧ _ => hi' h.2)]; rfl
      have hi' : i.rtype.val ≤ 9 := hi
      rw [ite_eq_left lo,ite_eq_left hi,ite_eq_left (show 4 ≤ i.rtype.val ∧ i.rtype.val ≤ 9 from ⟨lo',hi'⟩)]
      obtain ⟨x,p1,p1',vx⟩ := minus16 i.rtype 4#u16 lo'
      change x.val = i.rtype.val - 4 at vx
      obtain ⟨v,null,h⟩ := to_null i x
      have r := run v (.relative i.rtype.val) (fun w => by
        have := null_rule i fixed zero' x.val v h w
        rwa [show 4 + x.val = i.rtype.val by omega] at this)
      simp only [p1,p1',lift,null,bind_ok,bind_tc_ok]
      exact r
  · have m' : ¬i.machine.val = 0x8664 := fun h => m (type_is _ _ h)
    rw [ite_eq_right m,ite_eq_right m']
    by_cases a : i.machine = 43620#u16
    swap
    · have a' : ¬i.machine.val = 0xaa64 := fun h => a (type_is _ _ h)
      rw [ite_eq_right a,ite_eq_right a']; rfl
    have a' : i.machine.val = 0xaa64 := by rw [a]; rfl
    rw [ite_eq_left a,ite_eq_left a']
    split
    · rename_i t
      have t' : i.rtype.val = 2 := by rw [t]; rfl
      rw [ite_eq_left t']
      have r := run _ _ (rva_null_rule i fixed zero')
      simp only [lift,bind_ok,bind_tc_ok]
      exact r
    · rename_i t
      have t' : i.rtype.val = 17 := by rw [t]; rfl
      rw [ite_eq_right (by omega),ite_eq_left t']
      obtain ⟨v,null,h⟩ := to_null i 0#u16
      have r := run v (.relative 4) (null_rule i fixed zero' 0 v h)
      simp only [null,bind_ok,bind_tc_ok]
      exact r
    · rename_i t u
      rw [ite_eq_right (fun h => t (type_is _ _ h)),ite_eq_right (fun h => u (type_is _ _ h))]; rfl

#print axioms null_call
#print axioms write_null_call
#print axioms apply_unresolved

end PeRelocForced
