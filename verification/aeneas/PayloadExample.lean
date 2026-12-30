import DynamicPayload
import ClaimedSymbols

/-! A file of 32 bytes for `DynamicPayload.stored`: the strings `x` at 0 and one symbol at 8. `bytemuck` gives the 24 bytes of the symbol as the claim's reader takes them. -/
open Aeneas Aeneas.Std Result bald_output_dyn_symbols
open PartialLoop (Gives)
open DynamicPayload
namespace PayloadExample

inductive World : Type
instance kinds : Foreign World where

def bytes (l : List bald_elf_abi.Sym) : Bytes := l.flatMap fun s => (ClaimedSymbols.seen s).bytes.map fun n => ⟨BitVec.ofNat 8 n⟩

open Classical in
noncomputable instance answers : Calls World where
  function0 _ f := ok (.Ok (),f)
  function1 {A B} _ _ s := if h : A = bald_elf_abi.Sym ∧ B = Std.U8 then
      if short : (bytes (h.1 ▸ s : Slice bald_elf_abi.Sym).val).length ≤ Std.Usize.max then ok (h.2 ▸ (.from (bytes (h.1 ▸ s : Slice bald_elf_abi.Sym).val) short : Slice Std.U8)) else fail .panic
    else fail .panic

open Classical in
theorem casts : Casts (σ := World) bytes := by
  intro s r ran
  change (if h : bald_elf_abi.Sym = bald_elf_abi.Sym ∧ Std.U8 = Std.U8 then _ else _) = ok r at ran
  rw [dite_eq_left ⟨rfl,rfl⟩] at ran
  split at ran
  · obtain rfl : _ = r := by simpa using ran
    exact Slice.from_val _ _
  · simp at ran

def file : Slice Std.U8 := .from (List.replicate 32 7#u8) (by simp; scalar_tac)
def strings : Slice Std.U8 := .from [0#u8,120#u8,0#u8] (by simp; scalar_tac)
def symbol : bald_elf_abi.Sym := ⟨1#u32,18#u8,0#u8,1#u16,4096#u64,8#u64⟩

/-- Both payloads are at their places, and the bytes between them stay. -/
theorem payloads (par : bald_par.Par) : Gives (write_symbol_payloads (σ := World) (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice Std.U8))
      bald_par.Par.Insts.Bald_output_dyn_symbolsCopyTable file .X86_64 none (⟨0#usize,3#usize⟩,strings) (⟨8#usize,32#usize⟩,.from [symbol] (by simp; scalar_tac)) par)
    fun r => r.1 = .Ok () → r.2.val.map (·.val) = [0,120,0,7,7,7,7,7] ++ [1,0,0,0,18,0,1,0,0,16,0,0,0,0,0,0,8,0,0,0,0,0,0,0] := by
  refine Gives.imp (stored _ (·.val) _ par bytes casts slices (parallel par) file none (⟨0#usize,3#usize⟩,strings) (⟨8#usize,32#usize⟩,_) (by simp) (by simp [strings])) fun r h yes => ?_
  rw [(h yes).2.2.2]
  simp only [file,strings,Slice.from_val,path]
  decide

#print axioms payloads
end PayloadExample
