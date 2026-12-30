import GotScan
import GotRewrite
open Aeneas Aeneas.Std Result bald_got_reach bald_got_reach.bald_x86_got_relax Got.Forms Got.Range
/-! Loads through the GOT that meet the assumptions about reach and rewriting. -/
namespace GotReachExample
open Got.Rewrite Got.Scan

/-- `add r9, [rip+disp32]`: 4C 03 0D. The classifier takes it for 64-bit arithmetic on register 9. -/
theorem add_classified : ∃ i, Loads .Rex 0x4c 3 0xd i ∧ Named (form 42 (some 0x4c) none 3 0xd true false) i ∧ i.op = .arith 0 ∧ i.wide ∧ i.register = 9 := by
  obtain ⟨i,loaded,named⟩ := classified 42 .Rex (some 0x4c) none 3 0xd true false rfl (by unfold Operand; decide) nofun (by simp)
  obtain ⟨shaped,op,mode,rip,wide,register⟩ := id loaded
  exact ⟨i,loaded,named,(Option.some.inj op).symm,wide.mpr (by unfold W; decide),register⟩

/-- The same instruction with four bytes of room for the distance. -/
def code : Slice Std.U8 := .from [0x4c#u8,3#u8,0xd#u8,0#u8,0#u8,0#u8,0#u8] (by simp; scalar_tac)

/-- Its rewritten form still adds to register 9, and the rest of the code stays. -/
theorem add_rewritten : ∃ r p op m i, rewrite_immediate code 3#usize .RelaxAluToImmediate .Rex = ok r ∧ r.val.length = 7 ∧ Immediate .Rex p op m i ∧ i.register = 9 ∧
    ∀ k, 3 ≤ k → r.val[k]? = code.val[k]? := by
  obtain ⟨i,loaded,named,_,_,register⟩ := add_classified
  obtain ⟨r,p,op,m,run,len,_,_,_,immediate,rest⟩ := rewrite_exact code 3#usize .RelaxAluToImmediate .Rex 0x4c#u8 3#u8 0xd#u8 i (by simp [code]) (by decide) (by intro; decide)
    (by intro; simp [back,code]) (by simp [back,code]) (by simp [back,code]) loaded
    (by rwa [show form 42 (some 0x4c) none 3 0xd true false = .RelaxAluToImmediate by decide] at named)
  refine ⟨r,p,op,m,i,run,by rw [len]; simp [code],immediate,register,fun k le => rest k ?_ ?_ ?_⟩ <;> simp <;> omega

/-- A `mov` with R_X86_64_GOTPCREL, 4096 bytes behind its variable, is in reach. With 2^31 bytes in between, it needs the slot. -/
theorem legacy_reaches : x86_in_reach .RelaxMovToLea 9#u32 true false (some 0x402000#u64,(-4)#i64,0x403000#i64) = ok true ∧
    x86_in_reach .RelaxMovToLea 9#u32 true false (some 0x402000#u64,(-4)#i64,0x80402000#i64) = ok false := by
  constructor <;> rw [legacy_exact _ _ _ _ _ _ _ (by decide) (by decide) (by decide)] <;> congr 1

/-- If relaxation moves the instruction by 16 bytes, it still needs no slot. -/
theorem still_reaches : ∃ g, gotpcrel_reach 0#i64 .RelaxMovToLea 9#u32 true false (UScalar.hcast .I64 0x402000#u64,(-4)#i64,0x402ff0#i64) = ok g ∧ g ≠ .Slot :=
  scan_covers .RelaxMovToLea 9#u32 true false false 0x402000#u64 0x402000#u64 (-4)#i64 0x403000#i64 0x402ff0#i64 16 (by decide) (.inl rfl) legacy_reaches.1 (by decide) (by decide +kernel) (.inl rfl)

#print axioms add_classified
#print axioms add_rewritten
#print axioms legacy_reaches
#print axioms still_reaches
end GotReachExample
