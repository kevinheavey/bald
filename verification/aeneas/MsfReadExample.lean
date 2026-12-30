import MsfRead
import MsfImageExample

/-! The reader gets both streams of the file of `MsfImageExample` back. -/
open Aeneas Aeneas.Std Result bald_pdb_msf
namespace MsfReadExample
open MsfImageExample MsfRead

def slice (l : List Std.U8) : Slice Std.U8 := if h : l.length ≤ Std.Usize.max then .from l h else .from [] (by simp)
theorem slice_val {l : List Std.U8} (h : l.length ≤ Std.Usize.max) : (slice l).val = l := by simp [slice,h]

/-- A file in memory. -/
def memory : bald_file_ranges.Ranges (Slice Std.U8) where
  size s := ok (Slice.len s)
  range s k n := ok (if k.val + n.val ≤ s.val.length then some (.Borrowed (slice ((s.val.drop k.val).take n.val))) else none)
  array _ _ _ := fail .undef

theorem backed (s : Slice Std.U8) : Backed memory s s.val where
  size := ⟨_,rfl,by simp⟩
  range k n := by
    refine ⟨_,rfl,?_⟩
    by_cases h : k.val + n.val ≤ s.val.length
    · rw [ite_eq_left h,ite_eq_left h]
      refine ⟨_,rfl,?_⟩
      have := s.property
      exact slice_val (by simp; omega)
    · rw [ite_eq_right h,ite_eq_right h]

/-- **Both streams come back**, the empty one too. -/
theorem streams_back : ∃ (n : Std.Usize) (l : alloc.vec.Vec Found), msf.streams memory (slice file) = ok (.Ok (n,l)) ∧ l.val.length = 2 ∧
    ∃ len own r, l.val[0]? = some (some (len,own)) ∧ msf.gather (alloc.vec.Vec.new _) (slice file) len own.deref n = ok r ∧
      r.val = List.replicate 512 17#u8 ++ [18#u8,19#u8] := by
  have is : (slice file).val = file := slice_val (by have := image.whole; scalar_tac)
  obtain ⟨n,l,run,count,each⟩ := read_back memory (slice file) (slice file) (backed _) 512 7 (is ▸ image)
  exact ⟨n,l,run,count,each 0 _ rfl⟩

#print axioms streams_back
end MsfReadExample
