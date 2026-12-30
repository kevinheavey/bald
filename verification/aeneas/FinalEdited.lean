import FinalSections
import EditedBytes

/-! The last pass over fields with the number of a section behind all others touches only those fields. -/
open Aeneas Aeneas.Std Result bald_pe_fast_reloc
open PeBytes PeStore
open LinkBytes (bytes)
open PeLink.Meaning (Edited)
namespace FinalEdited

private theorem one {a b : List Std.U8} {i : Nat} (h : part (raw a) i 1 = part (raw b) i 1) : a[i]? = b[i]? := by
  have h := congrArg (·[0]?) h
  simp only [part,List.getElem?_take,Nat.zero_lt_one,ite_true,List.getElem?_drop,Nat.add_zero,raw,List.getElem?_map] at h
  exact Option.map_injective (fun x y same => UScalar.eq_of_val_eq (congrArg (·.toNat) same)) h

theorem sections_alone {file file' : Slice Std.U8} {sites : Slice Std.Usize} (run : finish_absolute_sections file sites true = ok file')
    (room : ∀ k ∈ sites.val, k.val+2 ≤ file.val.length) (clear : sites.val.Pairwise fun j k => j.val+2 ≤ k.val ∨ k.val+2 ≤ j.val) :
    Edited (bytes file.val) (bytes file'.val) (sites.val.map fun k => (k.val,2)) := by
  obtain ⟨out,go,len,_,rest⟩ := FastRelocs.finish_counts file sites room clear
  obtain rfl : out = file' := by have := go.symm.trans run; simpa using this
  refine EditedBytes.edited len fun i free => one (rest i 1 fun k mem => ?_)
  have := free _ (List.mem_map_of_mem mem)
  dsimp only at this
  omega

#print axioms sections_alone
end FinalEdited
