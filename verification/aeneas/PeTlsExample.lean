import PeTlsStage

/-! `enough` for a program whose template has data of 16 and of 64 bytes. `#guard` runs `characteristics`. -/
open Aeneas Aeneas.Std Result bald_pe_tls_alignment
open PeLink
namespace PeTlsExample

/-- The directory of an x64 image at 0x140000000: the template is from 64 to 128, and the index at 128. -/
def bytes : List UInt8 :=
  [64,0,0,0x40,1,0,0,0, 128,0,0,0x40,1,0,0,0, 128,0,0,0x40,1,0,0,0, 0,0,0,0,0,0,0,0, 0,0,0,0, 0,0,0x70,0] ++ List.replicate 104 0
def memory : Memory := ⟨⟨bytes.toArray⟩,.x64,0x140000000,144,#[⟨".rdata",0,144,0,144,true,true,false⟩],#[],false,{}⟩

/-- There is no list of callbacks. -/
private theorem null : memory.pointer 24 = Except.ok none := by
  unfold Memory.pointer
  rw [show memory.number 24 memory.width = Except.ok 0 by decide +kernel]
  simp [memory,CoreLink.require,pure,Except.pure]
  rfl

theorem directory : memory.tlsAt 0 = Except.ok ⟨64,128,128,[],0,64⟩ := by
  unfold Memory.tlsAt Memory.callbacks
  simp only [show memory.width = 8 from rfl,Nat.zero_add,Nat.reduceMul,Nat.reduceAdd]
  rw [null,show memory.pointer 0 = Except.ok (some 64) by decide +kernel,show memory.pointer 8 = Except.ok (some 128) by decide +kernel,
    show memory.pointer 16 = Except.ok (some 128) by decide +kernel,show memory.number 36 4 = Except.ok 0x700000 by decide +kernel,
    show memory.number 32 4 = Except.ok 0 by decide +kernel]
  rfl

/-- What a compiler makes for `alignas(64) thread_local`. -/
def section_ : PeLink.Section := { (default : PeLink.Section) with «name» := ".tls$", flags := 0xc0000040, align := some 64, size := 64 }

#guard match (characteristics 0#u32 (.from [16#u64,64#u64] (by simp; scalar_tac))).match with
  | .ok c => c.val == 0x700000
  | _ => false

theorem aligned (l : Meaning.Link) (run : characteristics 0#u32 (.from [16#u64,64#u64] (by simp; scalar_tac)) = ok 0x700000#u32) : l.align section_ ≤ 64 := by
  refine PeTlsStage.enough (t := ⟨64,128,128,[],0,64⟩) run ?_ directory (by decide +kernel) ⟨64#u64,by simp,0xc0700040#u32,by decide,by decide +kernel⟩
  intro a mem
  simp only [Slice.from_val,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · exact .inr ⟨4,by decide,rfl⟩
  · exact .inr ⟨6,by decide,rfl⟩

#print axioms aligned
end PeTlsExample
