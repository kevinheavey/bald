import LayoutUserPlacement
import Straight
import AlignUp

/-! Where GNU mode puts an empty data segment in an x86-64 image with pages of 4 KiB: on the next page,
as far into it as the contents before it end, unless these end at a whole word or `drops_skew` says that nothing of that is kept. -/
open Aeneas Aeneas.Std Result bald_layout_user_placement
namespace EmptyData
set_option linter.unusedSimpArgs false

/-- An ordinary x86-64 link in GNU mode. -/
def cursor (separate : bald_layout_control.SeparateCode) (drops : Bool) : empty_data.Cursor := ⟨.X86_64,.Normal,separate,4096#u64,4096#u64,drops⟩

def next (n : Nat) : Nat := (n + 4095) / 4096 * 4096

private theorem raised (x : Std.U64) (room : x.val + 4096 < 2^64) :
    ∃ y, bald_arithmetic.align_up_pow2 x 4096#u64 = ok y ∧ y.val = next x.val := by
  have two : (4096#u64 : Std.U64).val.isPowerOfTwo := ⟨12,by decide⟩
  obtain ⟨m,sub,wrap,mv⟩ := Straight.minus64 4096#u64 1#u64 (by decide)
  obtain ⟨s,-,add,sv⟩ := Straight.plus64 x m (by rw [Std.U64.max_eq,mv]; simp; omega)
  refine ⟨s &&& ~~~m,?_,?_⟩
  · unfold bald_arithmetic.align_up_pow2
    simp only [core.num.U64.is_power_of_two,UScalar.is_power_of_two,two,decide_true,massert,ite_true,bind_ok,sub,wrap,lift]
    exact congrArg (fun a => ok (a &&& ~~~m)) add
  · rw [AlignUp.masked ((AlignUp.power_iff _).mp two) mv sv]
    rfl

private theorem low (x : Std.U64) {m : Std.U64} (mv : m.val = 4095) : (x &&& m).val = x.val % 4096 := by
  rw [UScalar.val_and,mv]
  exact Nat.and_two_pow_sub_one_eq_mod x.val 12

private theorem sum {a b : Std.U64} (room : a.val + b.val < 2^64) : ∃ c, a + b = ok c ∧ Std.U64.wrapping_add a b = c ∧ c.val = a.val + b.val :=
  Straight.plus64 a b (by rw [Std.U64.max_eq]; omega)

private theorem returns (x a : Std.U64) (two : a.val.isPowerOfTwo) : ∃ y, bald_arithmetic.align_up_pow2 x a = ok y := by
  have pos : 1 ≤ a.val := by obtain ⟨k,h⟩ := two; rw [h]; exact Nat.one_le_two_pow
  obtain ⟨m,sub,wrap,-⟩ := Straight.minus64 a 1#u64 pos
  unfold bald_arithmetic.align_up_pow2
  simp only [core.num.U64.is_power_of_two,UScalar.is_power_of_two,two,decide_true,massert,ite_true,bind_ok,sub,wrap,lift]
  exact ⟨_,rfl⟩

private theorem wide : core.cmp.impls.OrdU64.max 4096#u64 1#u64 = 4096#u64 := by decide
private theorem least : core.cmp.impls.OrdU64.min 4096#u64 4096#u64 = 4096#u64 := by decide
private theorem family : bald_elf_types.Arch.is_x86_family .X86_64 = ok true := by
  simp [bald_elf_types.Arch.is_x86_family,bald_elf_types.Arch.is_x86_64]
private theorem word : bald_elf_types.Arch.word_size .X86_64 = ok 8#u64 := by
  simp [bald_elf_types.Arch.word_size,bald_elf_types.Arch.is_32bit]
private theorem other : bald_args_elf.Magic.Insts.CoreCmpPartialEqMagic.eq .Normal .OMagic = ok false := by
  simp [bald_args_elf.Magic.Insts.CoreCmpPartialEqMagic.eq,Discriminant.read_discriminant,bald_args_elf.Magic.read_discriminant]
private theorem normal : bald_args_elf.Magic.Insts.CoreCmpPartialEqMagic.eq .Normal .Normal = ok true := by
  simp only [bald_args_elf.Magic.Insts.CoreCmpPartialEqMagic.eq]; rfl
private theorem not_i386 : core.cmp.PartialEq.ne.trait_default bald_elf_types.Arch.Insts.CoreCmpPartialEqArch .X86_64 .X86 = ok true := by
  simp [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,bald_elf_types.Arch.Insts.CoreCmpPartialEqArch.eq,
    Discriminant.read_discriminant,bald_elf_types.Arch.read_discriminant]
private theorem reads : bald_elf_types.PF_R = ok 4#u32 := by
  simp (disch := decide) only [bald_elf_types.PF_R,Straight.shl]
  rfl

/-- **The place of an empty data segment** behind contents that end at `x`. -/
theorem empty_exact (separate : bald_layout_control.SeparateCode) (drops : Bool) (x : Std.U64) (flags : Std.U32) (room : x.val + 8192 < 2^64) :
    ∃ v, (cursor separate drops).empty x flags = ok v ∧ x.val ≤ v.val ∧ v.val ≤ next x.val + 4096 ∧ (x.val % 8 = 0 ∨ drops = true → v.val = next x.val) := by
  obtain ⟨y,up,yv⟩ := raised x (by omega)
  have fits : next x.val < x.val + 4096 := by unfold next; omega
  have ge : x.val ≤ next x.val := by unfold next; omega
  obtain ⟨m,sub,wrap,mv⟩ := Straight.minus64 4096#u64 1#u64 (by decide)
  have mv : m.val = 4095 := mv
  obtain ⟨z,none_,wrap',zv⟩ := Straight.minus64 4096#u64 4096#u64 le_rfl
  obtain rfl : z = 0#u64 := UScalar.eq_of_val_eq (by simpa using zv)
  -- The next page.
  have at_ : (cursor separate drops).at x flags = ok y := by
    have nothing : ∀ a : Std.U64, a &&& 0#u64 = 0#u64 := fun a => UScalar.eq_of_val_eq (by rw [UScalar.val_and]; simp)
    obtain ⟨c,add,wrap₂,cv⟩ := sum (a := y) (b := 0#u64) (by simp; omega)
    obtain rfl : c = y := UScalar.eq_of_val_eq (by simpa using cv)
    unfold empty_data.Cursor.at cursor
    simp only [other,family,wide,least,lift,bind_ok,Bool.false_eq_true,ite_false,ite_true,up,sub,wrap,none_,wrap',nothing,add,wrap₂]
  have least_ : x.val ≤ y.val ∧ y.val ≤ next x.val + 4096 ∧ (x.val % 8 = 0 ∨ drops = true → y.val = next x.val) := ⟨by omega,by omega,fun _ => yv⟩
  -- As far into it.
  have lo := low x mv
  obtain ⟨w,add,wrap₂,wv⟩ := sum (a := y) (b := x &&& m) (by omega)
  obtain ⟨p,after⟩ := returns y 1#u64 ⟨0,by decide⟩
  obtain ⟨q,after'⟩ := returns w 1#u64 ⟨0,by decide⟩
  have one : core.cmp.impls.OrdU64.max 1#u64 1#u64 = 1#u64 := by decide
  have multiple : core.num.U64.is_multiple_of x 8#u64 = ok (decide (x.val % 8 = 0)) := by
    simp [core.num.U64.is_multiple_of,UScalar.is_multiple_of]
    rfl
  have start : (cursor separate drops).empty x flags = if x.val % 8 = 0 then ok y else
      Std.bind ((cursor separate drops).bounds x flags 1#u64) fun p => ok p.1 := by
    unfold empty_data.Cursor.empty
    simp only [show (cursor separate drops).arch = .X86_64 from rfl,not_i386,word,bind_ok,ite_true,multiple,at_,decide_eq_true_eq]
    rfl
  rw [start]
  by_cases h : x.val % 8 = 0
  · exact ⟨y,by rw [ite_eq_left h],least_⟩
  rw [ite_eq_right h]
  have either : (∃ e, (cursor separate drops).bounds x flags 1#u64 = ok (y,e)) ∨ drops = false ∧ ∃ e, (cursor separate drops).bounds x flags 1#u64 = ok (w,e) := by
    unfold empty_data.Cursor.bounds
    simp only [show (cursor separate drops).arch = .X86_64 from rfl,show (cursor separate drops).magic = .Normal from rfl,
      show (cursor separate drops).page = 4096#u64 from rfl,show (cursor separate drops).separate = separate from rfl,show (cursor separate drops).drops_skew = drops from rfl,
      normal,family,reads,bind_ok,ite_true,wide,up,sub,wrap,lift,add,wrap₂,at_,one]
    cases drops
    swap
    · exact .inl ⟨p,by simp only [Bool.not_true,Bool.false_eq_true,ite_true,ite_false,bind_ok,after]⟩
    simp only [Bool.not_false,Bool.false_eq_true,ite_true,ite_false]
    by_cases r : flags = 4#u32
    · exact .inr ⟨trivial,q,by simp only [r,ite_true,bind_ok,after']⟩
    · obtain ⟨b,same⟩ : ∃ b, bald_layout_control.SeparateCode.Insts.CoreCmpPartialEqSeparateCode.eq separate .Off = ok b := by
        simp only [bald_layout_control.SeparateCode.Insts.CoreCmpPartialEqSeparateCode.eq]
        exact ⟨_,rfl⟩
      simp only [r,ite_false,same,bind_ok]
      cases b
      · exact .inl ⟨p,by simp only [Bool.false_eq_true,ite_false,bind_ok,after]⟩
      · by_cases n : flags = 0#u32
        · exact .inl ⟨p,by simp [n,after]⟩
        · exact .inr ⟨trivial,q,by simp [n,after']⟩
  rcases either with ⟨e,run⟩|⟨keeps,e,run⟩
  · exact ⟨y,by rw [run,bind_ok],least_⟩
  · exact ⟨w,by rw [run,bind_ok],by omega,by omega,fun k => k.elim (fun k => absurd k h) fun k => by rw [keeps] at k; cases k⟩

#print axioms empty_exact
end EmptyData
