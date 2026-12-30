import GotRight

/-! Uses of the GOT that stay, because `f` at 4 GiB is out of reach for the instruction: a load, a comparison and a call, each with its field at offset 3 or 2. And a comparison that becomes
one with a number. -/
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section bald_output_apply_x86_64_section.bald_output_apply_x86_64
namespace GotKeptExample
open GotWritten

/-- `mov f@GOTPCREL(%rip), %rax` -/
def load : Slice Std.U8 := .from [0x48#u8,0x8b#u8,0x05#u8,0#u8,0#u8,0#u8,0#u8] (by scalar_tac)
/-- `cmp f@GOTPCREL(%rip), %rax` -/
def compare : Slice Std.U8 := .from [0x48#u8,0x3b#u8,0x05#u8,0#u8,0#u8,0#u8,0#u8] (by scalar_tac)
/-- `call *f@GOTPCREL(%rip)` -/
def call : Slice Std.U8 := .from [0xff#u8,0x15#u8,0#u8,0#u8,0#u8,0#u8] (by scalar_tac)

def f : Std.I64 := 0x100000000#i64

theorem far (kind : bald_x86_got_relax.GotUse) (some_ : kind ≠ .Slot) (imm : Bool) : bald_x86_got_relax.GotWrite.decide kind 42#u32 false imm (f,(-4)#i64,3#i64) = ok .Slot := by
  have stays : Got.Range.settle 0 kind (42#u32 : Std.U32).val false imm f.val (Got.Range.distance f.val (-4) 3) = .Slot := by
    cases kind <;> cases imm <;> first | exact absurd rfl some_ | decide +kernel
  rw [decided kind _ _ _ _ _ _ some_,show ((-4)#i64 : Std.I64).val = -4 from rfl,show (3#i64 : Std.I64).val = 3 from rfl,stays]

/-- **All three keep their word of the GOT.** -/
theorem kept : got.relax load 3#usize (42#u32,.RelaxMovToLea) (false,true) (103#u8,false) (f,(-4)#i64,3#i64) = ok (false,load) ∧
    got.relax compare 3#usize (42#u32,.RelaxAluToImmediate) (false,true) (103#u8,false) (f,(-4)#i64,3#i64) = ok (false,compare) ∧
    got.relax call 2#usize (41#u32,.RelaxCallToDirect) (false,false) (103#u8,false) (f,(-4)#i64,2#i64) = ok (false,call) := by
  refine ⟨?_,?_,?_⟩
  · refine Apply.keep_load load 3#usize 42#u32 false 103#u8 false f (-4)#i64 3#i64 (.inl rfl) true ?_ (far _ (by decide) _) (by decide) ?_
    · rw [fallback]; exact congrArg ok (by decide +kernel)
    · exact (by decide : ([0x48#u8,0x8b#u8,0x05#u8,0#u8,0#u8,0#u8,0#u8] : List Std.U8)[1]? = some (Apply.byte 0x8b))
  · exact Apply.keep_arithmetic compare 3#usize 42#u32 (.inl rfl) false true (103#u8,false) (f,(-4)#i64,3#i64) (far _ (by decide) _)
  · exact Apply.keep_branch call 2#usize 41#u32 false 103#u8 false f (-4)#i64 2#i64 (x := 0xfffffffa) (by simp [Apply.Is,f]) false .RelaxCallToDirect (.inr (.inl ⟨rfl,by decide +kernel⟩))

/-- **With an absolute symbol at 0x1000**, the comparison has the number itself: `cmp $0x1000, %rax`. -/
theorem compared : ∃ t, got.relax compare 3#usize (42#u32,.RelaxAluToImmediate) (false,true) (103#u8,false) (0x1000#i64,(-4)#i64,3#i64) = ok (true,t) ∧
    t.val = [0x48#u8,0x81#u8,0xf8#u8,0#u8,0x10#u8,0#u8,0#u8] := by
  have choice : bald_x86_got_relax.GotWrite.decide .RelaxAluToImmediate 42#u32 false true (0x1000#i64,(-4)#i64,3#i64) = ok (.Immediate ⟨.RelaxAluToImmediate,.Rex,IScalar.hcast .U32 (0x1000#i64 : Std.I64)⟩) := by
    have : Got.Range.settle 0 .RelaxAluToImmediate (42#u32 : Std.U32).val false true (0x1000#i64 : Std.I64).val (Got.Range.distance (0x1000#i64 : Std.I64).val ((-4)#i64 : Std.I64).val (3#i64 : Std.I64).val) =
      .Immediate .Rex := by decide +kernel
    rw [decided _ _ _ _ _ _ _ (by decide),this]
  have edit := Got.Rewrite.edits compare 3#usize 0#usize 1#usize 2#usize .RelaxAluToImmediate .Rex 0x48#u8 0x3b#u8 0x05#u8 ⟨.arith 7,True,0⟩ (by decide) (by decide) (fun _ => by decide)
    (fun _ => by decide) (by decide) (by decide) (fun _ => rfl) (fun _ => rfl) rfl ⟨show 72/16 = 4 by decide,by decide,by decide,by decide,by simp [Got.Rewrite.W],by decide⟩ ⟨nofun,trivial⟩
  obtain ⟨t,run,is⟩ := Apply.relax_immediate compare 3#usize 42#u32 (.inl rfl) false true (103#u8,false) (0x1000#i64,(-4)#i64,3#i64) choice edit (by simp [compare,Slice.from_val])
  refine ⟨t,run,?_⟩
  rw [is]
  simp only [Slice.set_val_eq,reduceCtorEq,ite_false,show compare.val = [0x48#u8,0x3b#u8,0x05#u8,0#u8,0#u8,0#u8,0#u8] from Slice.from_val _ _]
  decide +kernel

/-- The three bytes before the number say so: they still compare `%rax`, now with a number. -/
theorem number_compared : ∃ r p op m, bald_x86_got_relax.rewrite_immediate compare 3#usize .RelaxAluToImmediate .Rex = ok r ∧ r.val.length = 7 ∧ Got.Forms.back r.val 3 3 = some p ∧
    Got.Forms.back r.val 3 2 = some op ∧ Got.Forms.back r.val 3 1 = some m ∧ Got.Rewrite.Immediate .Rex p op m ⟨.arith 7,True,0⟩ := by
  obtain ⟨r,p,op,m,run,size,a,b,c,is,_⟩ := Got.Rewrite.rewrite_exact compare 3#usize .RelaxAluToImmediate .Rex 0x48#u8 0x3b#u8 0x05#u8 ⟨.arith 7,True,0⟩ (by simp [compare,Slice.from_val]) (by decide)
    (fun _ => by decide) (fun _ => by rw [show compare.val = [0x48#u8,0x3b#u8,0x05#u8,0#u8,0#u8,0#u8,0#u8] from Slice.from_val _ _]; decide) (by rw [show compare.val = [0x48#u8,0x3b#u8,0x05#u8,0#u8,0#u8,0#u8,0#u8] from Slice.from_val _ _]; decide) (by rw [show compare.val = [0x48#u8,0x3b#u8,0x05#u8,0#u8,0#u8,0#u8,0#u8] from Slice.from_val _ _]; decide)
    ⟨show 72/16 = 4 by decide,by decide,by decide,by decide,by simp [Got.Rewrite.W],by decide⟩ ⟨nofun,trivial⟩
  exact ⟨r,p,op,m,run,size.trans (by simp [compare,Slice.from_val]),a (by decide),b,c,is⟩

#print axioms kept
#print axioms number_compared
#print axioms compared
end GotKeptExample
