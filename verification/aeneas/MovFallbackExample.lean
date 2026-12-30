import MovFallback
/-! `mov x@GOTPCREL(%rip), %rax` at address 0x402000, first with `x` at 0x401000, then with one that is 4 GiB away. -/
open Aeneas Aeneas.Std Result bald_output_apply_x86_64 bald_output_apply_x86_64.bald_x86_got_relax
namespace MovFallback.Example

/-- The code of the input, and what Bald writes first: a `lea`. -/
def code : Slice Std.U8 := .from [0x48#u8,0x8b#u8,0x05#u8,0#u8,0#u8,0#u8,0#u8,0xc3#u8] (by simp; scalar_tac)
def tried : Slice Std.U8 := .from [0x48#u8,0x8d#u8,0x05#u8,0#u8,0#u8,0#u8,0#u8,0xc3#u8] (by simp; scalar_tac)

/-- **In reach, the `lea` stays** and leads to `x`. -/
theorem near_ : GotWrite.decide .RelaxMovToLea 9#u32 false false (0x401000#i64,(-4)#i64,0x402003#i64) = ok .PcRelative ∧
    ∃ out, got.rewrite_out_of_reach tried 3#usize 9#u32 .RelaxMovToLea (false,false) (0x401000#i64,(-4)#i64,0x402003#i64) = ok (true,out) ∧
      out.val.length = 8 ∧ out.val[1]? = some 0x8d#u8 ∧ Stub.signed (Stub.field out.val 3 4) = 0x401000-0x402007 ∧ out.val[7]? = some 0xc3#u8 := by
  constructor
  · obtain ⟨d,run,val⟩ := sap_exact 0x401000#i64 (-4)#i64 0x402003#i64
    exact fast_path_agrees .RelaxMovToLea 9#u32 false false _ _ _ d (.inl rfl) run (by rw [check_exact,val]; exact congrArg ok (by decide +kernel))
  · obtain ⟨out,run,is⟩ := legacy_exact code tried 3#usize 9#u32 .RelaxMovToLea false false 0x401000#i64 (-4)#i64 0x402003#i64 (.inl rfl) (by decide) (by decide)
      (by simp [code,Slice.from_val]) (by simp [code,Slice.from_val]) (by simp [code,tried,Slice.from_val])
    have reach : Near (distance (0x401000#i64).val ((-4)#i64).val (0x402003#i64).val) := by decide +kernel
    rw [ite_eq_left reach] at is
    refine ⟨out,by rw [run,decide_eq_true reach],is.1.trans (by simp [code,Slice.from_val]),is.2.1,is.2.2.1.trans (by decide +kernel),(is.2.2.2 7 (by decide) (by decide)).trans (by simp [code,Slice.from_val])⟩

/-- **Out of reach, the `mov` comes back** as it was. -/
theorem far_ : got.rewrite_out_of_reach tried 3#usize 9#u32 .RelaxMovToLea (false,false) (0x100401000#i64,(-4)#i64,0x402003#i64) = ok (false,code) := by
  obtain ⟨out,run,is⟩ := legacy_exact code tried 3#usize 9#u32 .RelaxMovToLea false false 0x100401000#i64 (-4)#i64 0x402003#i64 (.inl rfl) (by decide) (by decide)
    (by simp [code,Slice.from_val]) (by simp [code,Slice.from_val]) (by simp [code,tried,Slice.from_val])
  have reach : ¬Near (distance (0x100401000#i64).val ((-4)#i64).val (0x402003#i64).val) := by decide +kernel
  rw [ite_eq_right reach] at is
  rw [run,is,decide_eq_false reach]

#print axioms near_
#print axioms far_
end MovFallback.Example
