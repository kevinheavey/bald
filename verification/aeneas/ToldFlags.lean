import DynamicFlags
import DynamicFlagsCases

/-! What a loader learns from the two words of flags that layout computes: the conditions about binding time, search order and flags in ClaimedTags. -/
open Aeneas Aeneas.Std Result bald_layout_build_options DynamicFlags
namespace ToldFlags
open bald_layout_dyn_init bald_got_types bald_elf_types

theorem single (x i : Nat) : (x &&& 2^i ≠ 0) ↔ x.testBit i = true := by
  rw [Nat.and_two_pow]
  cases x.testBit i <;> simp
theorem whole (x i : Nat) : (x &&& 2^i == 2^i) = x.testBit i := by
  rw [Nat.and_two_pow]
  cases x.testBit i <;> simp

theorem or_bit (a b : Std.U64) (i : Nat) : (a ||| b).val.testBit i = (a.val.testBit i || b.val.testBit i) := by
  rw [UScalar.val_or,Nat.testBit_or]
theorem bit_bit (on : Bool) (x : Std.U64) (i : Nat) : (bit on x).val.testBit i = (on && x.val.testBit i) := by
  cases on <;> simp [bit]

/-- The bits of DT_FLAGS_1 that an executable from GNU ld drops: DF_1_NODELETE, DF_1_INITFIRST and DF_1_NOOPEN. -/
def kept (shared lld : Bool) (modern : Std.U64) : Std.U64 := if shared || lld then modern else modern &&& ~~~0x68#u64

/-- **What the flags say.** Bits that the command asked for stay. -/
theorem flags_told {got : GotTable} {shared pie lld : Bool} {arch : Arch} {now symbolic : Bool} {old modern flags flags1 : Std.U64}
    (run : configure_dynamic_flags got (shared,pie,lld,arch) now symbolic old modern = ok (flags,flags1)) :
    (decide (flags.val &&& 8 ≠ 0) || flags1.val &&& 1 == 1) = (now || old.val.testBit 3 || (kept shared lld modern).val.testBit 0) ∧
    decide (flags.val &&& 2 ≠ 0) = (symbolic || old.val.testBit 1) ∧
    (flags.val &&& 1 == 1) = old.val.testBit 0 ∧
    (flags.val &&& 16 = 0 ↔ staticTls got arch shared pie lld = false ∧ old.val.testBit 4 = false) ∧
    (∀ i, i ≠ 0 → i ≠ 27 → (flags1.val &&& 2^i == 2^i) = (kept shared lld modern).val.testBit i) ∧
    (flags1.val &&& 0x08000000 != 0) = (pie && !shared || (kept shared lld modern).val.testBit 27) := by
  rw [flags_exact] at run
  have e := Result.ok_injective run
  obtain ⟨e1,e2⟩ := Prod.ext_iff.mp e
  dsimp only at e1 e2
  subst e1 e2
  have two (n i : Nat) (v : Std.U64) (is : v.val = 2^n) : v.val.testBit i = decide (n = i) := by rw [is,Nat.testBit_two_pow]
  have b8 (i) := two 3 i 8#u64 rfl
  have b2 (i) := two 1 i 2#u64 rfl
  have b16 (i) := two 4 i 16#u64 rfl
  have b1 (i) := two 0 i 1#u64 rfl
  have b27 (i) := two 27 i 0x8000000#u64 rfl
  have bits (i : Nat) : (bit now 8#u64 ||| bit symbolic 2#u64 ||| bit (staticTls got arch shared pie lld) 16#u64 ||| old).val.testBit i =
      (now && decide (3 = i) || symbolic && decide (1 = i) || staticTls got arch shared pie lld && decide (4 = i) || old.val.testBit i) := by
    simp only [or_bit,bit_bit,b8,b2,b16]
  have bits1 (i : Nat) : (bit (pie && !shared) 0x8000000#u64 ||| bit now 1#u64 ||| kept shared lld modern).val.testBit i =
      ((pie && !shared) && decide (27 = i) || now && decide (0 = i) || (kept shared lld modern).val.testBit i) := by
    simp only [or_bit,bit_bit,b27,b1]
  change (decide (_ &&& 2^3 ≠ 0) || (bit (pie && !shared) 0x8000000#u64 ||| bit now 1#u64 ||| kept shared lld modern).val &&& 2^0 == 2^0) = _ ∧
    decide (_ &&& 2^1 ≠ 0) = _ ∧ (_ &&& 2^0 == 2^0) = _ ∧ (_ &&& 2^4 = 0 ↔ _) ∧ (∀ i, i ≠ 0 → i ≠ 27 →
      ((bit (pie && !shared) 0x8000000#u64 ||| bit now 1#u64 ||| kept shared lld modern).val &&& 2^i == 2^i) = _) ∧
    ((bit (pie && !shared) 0x8000000#u64 ||| bit now 1#u64 ||| kept shared lld modern).val &&& 2^27 != 0) = _
  refine ⟨?_,?_,?_,?_,fun i a b => ?_,?_⟩
  · simp only [single,whole,bits,bits1]; cases now <;> simp
  · simp only [single,bits]; simp
  · simp only [whole,bits]; simp
  · rw [← not_iff_not,← ne_eq,single,bits]; cases staticTls got arch shared pie lld <;> simp
  · simp only [whole,bits1]; simp [Ne.symm a,Ne.symm b]
  · rw [Bool.eq_iff_iff,bne_iff_ne,single,bits1]; simp

/-- An x86-64 library from `ld.bfd -shared -z now -Bsymbolic -z origin -z nodelete` with a thread-local variable at a negative offset. A loader binds all functions at
once, looks in the library first, expands `$ORIGIN`, knows that the library needs static thread-local storage, never unloads it, and doesn't take it for a program. -/
theorem flags_library : ∃ flags flags1, configure_dynamic_flags DynamicFlagsCases.table (true,false,false,.X86_64) true true 1#u64 0x88#u64 = ok (flags,flags1) ∧
    (decide (flags.val &&& 8 ≠ 0) || flags1.val &&& 1 == 1) = true ∧ decide (flags.val &&& 2 ≠ 0) = true ∧ (flags.val &&& 1 == 1) = true ∧ flags.val &&& 16 ≠ 0 ∧
    (flags1.val &&& 2^3 == 2^3) = true ∧ (flags1.val &&& 2^1 == 2^1) = false ∧ (flags1.val &&& 0x08000000 != 0) = false := by
  have run := flags_exact DynamicFlagsCases.table true false false .X86_64 true true 1#u64 0x88#u64
  have slot : staticTls DynamicFlagsCases.table .X86_64 true false false = true := by
    simp [staticTls,reports,addressesOnly,DynamicFlagsCases.table,threadOffset]
  obtain ⟨a,b,c,d,e,f⟩ := flags_told run
  refine ⟨_,_,run,a.trans (by simp),b.trans (by simp),c.trans rfl,fun none_ => ?_,(e 3 (by decide) (by decide)).trans rfl,(e 1 (by decide) (by decide)).trans rfl,f.trans rfl⟩
  rw [(d.mp none_).1] at slot
  cases slot

#print axioms flags_told
#print axioms flags_library
end ToldFlags
