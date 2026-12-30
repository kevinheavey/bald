import TlsRecords

/-! A shared library with two thread-local variables: name 0 has the dynamic symbol 5, which the loader looks up, and name 1 is at 0x3010 in this file, whose block starts at 0x3000.
Bald writes each kind of relocation for them. -/
open Aeneas Aeneas.Std Result bald_output_dyn_records bald_output_dyn_records.bald_got_key bald_output_dyn_records.bald_got_types
namespace TlsRecordsExample
open TlsRecords

-- Which foreign types and functions there are depends on the rest of the workspace.
set_option linter.unusedTactic false in
instance : Foreign Unit := by
  constructor
  all_goals intros
  all_goals exact Unit
set_option linter.unusedTactic false in
/-- Another crate knows the dynamic symbol 5 and the address 0x3010. -/
instance : Calls Unit := by
  constructor
  all_goals first
    | exact fun (_ : bald_layout_types.DynsymMap) (_ : bald_input_types.GlobalId) => ok 5#u32
    | exact fun (_ : GotTarget) _ _ => ok 0x3010#u64
    | exact fun _ _ (_ : GotTarget) => ok false
    | exact (ok 0#u8 : Result Std.U8)
    | exact fun _ _ _ (_ : bald_input_types.InputSymbolId) => ok none
    | exact fun _ _ _ (_ : bald_input_types.GlobalId) => ok none
    | exact fun _ _ _ (_ : GotTarget × Std.I64) => ok (.Ok none)
    | exact fun _ x => ok x
    | intros; exact fail .panic

/-- Every table is empty, every number zero and every condition false. -/
macro "blank" : tactic => `(tactic| repeat' first
  | exact () | exact false | exact 0#u64 | exact 0#u32 | exact 0#u16 | exact 0#u8 | exact 0#usize | exact none
  | exact alloc.vec.Vec.new _ | exact Slice.from [] (by simp) | exact "" | exact Array.repeat _ (0#u64) | exact Array.repeat _ (0#u32)
  | exact Array.repeat _ none | exact id | constructor!)

/-- In the round for the descriptors with a table of their own, `plt` holds. -/
def slots (plt apart : Bool) (kinds : tls.Kinds) : Slots Unit where
  got := ⟨⟨[]⟩,none,alloc.vec.Vec.new _,0#u64,8#u64,0#u64,false,false,0#u32,none,none⟩
  flags := .from [1#u8,0#u8] (by scalar_tac)
  dynsyms := .Sparse ⟨[(0#u32,5#u32)]⟩
  resolution := by blank
  symbols := .from [] (by simp)
  module := ⟨true,true,0x3000#u64,0#u64,0#u64⟩
  kinds := kinds
  plt := plt
  apart := apart

/-- The types of x86-64, i386 and AArch64. -/
def x86 : tls.Kinds := ⟨18#u32,16#u32,17#u32,36#u32⟩
def i386 : tls.Kinds := ⟨14#u32,35#u32,36#u32,41#u32⟩
def arm : tls.Kinds := ⟨1030#u32,1028#u32,1029#u32,1031#u32⟩

variable {plt apart : Bool} {kinds : tls.Kinds}

theorem flags_are : (slots plt apart kinds).flags.index_usize (UScalar.cast .Usize 0#u32) = ok 1#u8 ∧ (slots plt apart kinds).flags.index_usize (UScalar.cast .Usize 1#u32) = ok 0#u8 := by
  constructor <;> simp [slots,Slice.index_usize]

theorem bit : bald_reloc_scan.GF_INTERPOSABLE = ok 1#u8 := by unfold bald_reloc_scan.GF_INTERPOSABLE; rfl

/-- The loader looks up name 0. -/
theorem first : At (slots plt apart kinds) (.Global 0#u32) (.found 5#u32) := by
  change bald_reloc.got_target_dynsym _ _ _ = _
  have five : (slots plt apart kinds).dynsyms.index 0#u32 = ok 5#u32 := rfl
  simp [bald_reloc.got_target_dynsym,bald_input_types.GlobalId.index,bit,core.bool.Bool.then,lift,five,flags_are.1,bald_reloc.got_target_dynsym.closure.Insts.CoreOpsFunctionFnOnceTupleDynamicSymbolId.call_once]

/-- Name 1 is in this file. -/
theorem second : At (slots plt apart kinds) (.Global 1#u32) (.here 0x3010#u64) := by
  refine ⟨?_,rfl⟩
  simp [bald_reloc.got_target_dynsym,bald_input_types.GlobalId.index,bit,core.bool.Bool.then,lift,flags_are.2]

theorem is {r x y x' y'} (h : Gives r x y) (one : x = x' := by decide +kernel) (two : y = y' := by decide +kernel) : Gives r x' y' := one ▸ two ▸ h

/-- **The distances.** For name 0 the relocation has the symbol 5 and no addend. For name 1 it has the distance 16 from the start of the block, which the loader adds to the place of the block.
Only the loader knows the place of name 0 in its block, and the linker that of name 1. i386 also has an entry with the opposite sign, for which the addend is negative. -/
theorem example_distances :
    Gives ((slots false false x86).records (.TpOff (.Global 0#u32))) (some (5*2^32+18,0)) none ∧ Gives ((slots false false x86).records (.TpOff (.Global 1#u32))) (some (18,16)) none ∧
    Gives ((slots false false x86).records (.DtpOff (.Global 0#u32))) (some (5*2^32+17,0)) none ∧ Gives ((slots false false x86).records (.DtpOff (.Global 1#u32))) none none ∧
    Gives ((slots false false i386).records (.NegTpOff (.Global 0#u32))) (some (5*2^32+37,0)) none ∧ Gives ((slots false false i386).records (.NegTpOff (.Global 1#u32))) (some (37,-16)) none :=
  ⟨is (offset (a := 0#i64) rfl (.inl ⟨_,rfl⟩) (by rfl) first),is (offset (a := 0#i64) rfl (.inl ⟨_,rfl⟩) (by rfl) second),
    is (block (a := 0#i64) rfl (.inl ⟨_,rfl⟩) (by rfl) first),is (block (a := 0#i64) rfl (.inl ⟨_,rfl⟩) (by rfl) second),is (negated rfl first),is (negated rfl second)⟩

/-- **The pairs**, with the number of the module and the place in its block, and the entry with only the number of this module. -/
theorem example_pairs :
    Gives ((slots false false x86).records (.TlsIndex (.Global 0#u32))) (some (5*2^32+16,0)) (some (5*2^32+17,0)) ∧
    Gives ((slots false false x86).records (.TlsIndex (.Global 1#u32))) (some (16,0)) none ∧ Gives ((slots false false x86).records .TlsLdIndex) (some (16,0)) none :=
  ⟨is (pair rfl first),is (pair rfl second),is (single rfl)⟩

/-- **The descriptors.** If they have a table of their own, the first round leaves them out, and the second has nothing else. AArch64 also has a type with signed pointers. -/
theorem example_descriptors :
    Gives ((slots false false x86).records (.TlsDesc (.Global 0#u32))) (some (5*2^32+36,0)) none ∧ Gives ((slots false false x86).records (.TlsDesc (.Global 1#u32))) (some (36,16)) none ∧
    Gives ((slots false true x86).records (.TlsDesc (.Global 1#u32))) none none ∧ Gives ((slots true true x86).records (.TlsDesc (.Global 1#u32))) (some (36,16)) none ∧
    Gives ((slots true true x86).records (.TlsIndex (.Global 0#u32))) none none ∧
    Gives ((slots false false arm).records (.AuthTlsDesc (.Global 1#u32))) (some (bald_aarch64_pauth.R_AARCH64_AUTH_TLSDESC.val,16)) none :=
  ⟨is (descriptor first (.inr rfl)),is (descriptor second (.inr rfl)),later rfl rfl,is (descriptor second (.inl rfl)),nothing (.inr (.inr ⟨rfl,by rintro ⟨_,⟨⟩⟩⟩)),is (signed second rfl)⟩

#print axioms example_distances
#print axioms example_pairs
#print axioms example_descriptors

end TlsRecordsExample
