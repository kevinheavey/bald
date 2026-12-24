import LayoutBinMergeNames

/-! Small inputs through the names of merged sections. -/
open Aeneas Aeneas.Std Result
open bald_layout_bin_merge_names
namespace MergeNamesCases

instance : Foreign Unit := ⟨Unit,Header,Unit⟩
instance : ForeignCalls Unit := ⟨fun _ _ h _ => ok (.Ok h)⟩

def slice {α : Type} (l : List α) (h : l.length ≤ Std.Usize.max := by first | (simp; done) | (simp; scalar_tac)) : Slice α := Slice.from l h

def header (align size : Std.U64) : Header := ⟨slice [120#u8],⟨0#u64,1#u32,0#u32⟩,align,size,slice []⟩

/-- Two sections of one name, whose alignments are 4 and 1: the alignment of the name, its number for each section, and its counts. -/
def NamesAligned : Option (List Nat × List Nat × List Nat × Nat) :=
  match (merge_names .alone () (slice []) (slice [header 4#u64 4#u64,header 1#u64 2#u64]) ⟨false,false,false,false,false,false,false⟩
      (slice [⟨⟨1#u32,by decide⟩⟩,⟨⟨2#u32,by decide⟩⟩]) (slice [2#usize,1#usize])).match with
  | .ok (.Ok n) => some (n.name_align.val.map (·.val),n.sec_ni.val.map (fun x : Std.U32 => x.val),n.representative_frags_by_name.val.map (·.val),n.representative_bytes.val)
  | _ => none

end MergeNamesCases
