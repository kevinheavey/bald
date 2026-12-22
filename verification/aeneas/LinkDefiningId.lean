import LinkDefiningFiles
import SourceId

/-! Recover a compact file number and an absolute ELF symbol
number using the two casts in Rust's InputSymbolId constructor. -/
open Aeneas Aeneas.Std Result SourceId LinkObjects
namespace LinkReference.Defining
set_option maxHeartbeats 3000000

def idOf (j : Job) (file index : Nat) : InputSymbolId :=
  ⟨Keys.narrow ((files j).idxOf file),Keys.narrow index⟩

def sourceId (j : Job) (file index : Nat) : Result InputSymbolId :=
  InputSymbolId.impl.from_usize_unchecked (Keys.hostIndex ((files j).idxOf file)) (Keys.hostIndex index)

theorem source_id (file index : Std.U32) :
    InputSymbolId.impl.from_usize_unchecked (UScalar.cast .Usize file) (UScalar.cast .Usize index) =
      ok ⟨file,index⟩ := by
  have cast (n : Std.U32) : UScalar.cast .U32 (UScalar.cast .Usize n) = n := by
    rw [UScalar.eq_equiv]; scalar_tac
  have fits (n : Std.U32) : n.val ≤ Std.U32.rMax := Nat.le_of_lt_succ n.hmax
  simp [InputSymbolId.impl.from_usize_unchecked,InputSymbolId.impl.new,FileId.impl.from_usize_unchecked,
    SymbolId.impl.from_usize_unchecked,massert,lift,cast,fits]

theorem rejected (file index : Std.Usize) (large : 2^32 ≤ file.val ∨ 2^32 ≤ index.val) :
    InputSymbolId.impl.from_usize_unchecked file index = fail .assertionFailure := by
  have bad : ¬(file.val ≤ Std.U32.rMax ∧ index.val ≤ Std.U32.rMax) := by
    change ¬(file.val ≤ 2^32-1 ∧ index.val ≤ 2^32-1)
    omega
  by_cases small : file.val ≤ Std.U32.rMax
  · have no : ¬index.val ≤ Std.U32.rMax := fun yes => bad ⟨small,yes⟩
    simp [InputSymbolId.impl.from_usize_unchecked,FileId.impl.from_usize_unchecked,
      SymbolId.impl.from_usize_unchecked,massert,lift,small,no]
  · simp [InputSymbolId.impl.from_usize_unchecked,FileId.impl.from_usize_unchecked,massert,lift,small]

theorem widen {k : Nat} (small : k < 2^32) :
    Keys.hostIndex k = UScalar.cast .Usize (Keys.narrow k) := by
  apply UScalar.eq_of_val_eq
  rw [Keys.wide,Keys.narrow_val small,Keys.host_index]
  rw [Usize.max,Usize.numBits,UScalarTy.Usize_numBits_eq]
  rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega

theorem identify {j : Job} (fits : FitsFiles j) {file index : Nat}
    (selected : file ∈ files j) (small : index < 2^32) :
    let id := idOf j file index
    sourceId j file index = ok id ∧ id.file.val = (files j).idxOf file ∧
      (files j)[id.file.val]? = some file ∧ id.sym.val = index := by
  have room := (List.idxOf_lt_length_iff.mpr selected).trans_le fits.1
  intro id
  have pos : id.file.val = (files j).idxOf file := Keys.narrow_val room
  refine ⟨?_,pos,?_,Keys.narrow_val small⟩
  · rw [sourceId,widen room,widen small,source_id]; rfl
  · rw [pos,List.getElem?_idxOf selected]

end LinkReference.Defining
