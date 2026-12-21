import KindQuota

/-! Position and work for an arbitrary number of reads. This includes
empty, truncated and unbounded streams and repeated reads at EOF. -/
open Aeneas Aeneas.Std Result probe
namespace Wasm.Kind.Probe
open Budget

theorem nextLine (n b : Std.Usize) (t : Nat) (s : Output) (valid : At n b t s) :
    ∃ line next, reader.next s = ok (line,next) ∧ Gives n b t line ∧ At n b (t+1) next := by
  obtain ⟨i,left,rfl,idx,hint⟩ := valid
  have bound := count_le n b
  by_cases zero : left.val = 0
  · exact ⟨_,_,shut _ _ _ _ zero,last n b t (by omega),i,left,rfl,by omega,by omega⟩
  have pos : 0 < left.val := by omega
  obtain ⟨k,sub,diff⟩ := returned (Std.Usize.sub_spec (x := left) (y := 1#usize) (by simp;omega))
  simp at diff
  by_cases empty : i = n
  · subst i
    exact ⟨_,_,finish _ _ _ _ pos sub,last n b t (by omega),n,k,rfl,by omega,by omega⟩
  have ne : i.val ≠ n.val := fun eq => empty (UScalar.eq_of_val_eq eq)
  have lt : t < reported n b := by omega
  obtain ⟨j,inc,calls,src⟩ := advance n i (by omega)
  exact ⟨_,_,read n i left _ j k pos sub inc src,give n b i j t lt (by omega) (by omega),
    j,k,rfl,by omega,by omega⟩

def skip (s : Output) : Nat → Result Output
  | 0 => ok s
  | t+1 => do
    let current ← skip s t
    let (_,next) ← reader.next current
    ok next

theorem reach (n b : Std.Usize) (t : Nat) (s : Output) (start : At n b 0 s) :
    ∃ curr, skip s t = ok curr ∧ At n b t curr := by
  induction t with
  | zero => exact ⟨_,rfl,start⟩
  | succ t ih =>
    obtain ⟨curr,run,valid⟩ := ih
    obtain ⟨line,next,step,_,good⟩ := nextLine n b t curr valid
    exact ⟨next,by rw [skip,run,bind_ok,step,bind_ok]; rfl,good⟩

def consumed (s : Output) : Std.Usize := s.iter.iter.iter.f

theorem calls (n b : Std.Usize) (t : Nat) (s : Output) (h : At n b t s) :
    (consumed s).val = min t (reported n b) := by
  obtain ⟨i,_,rfl,eq,_⟩ := h
  exact eq

#print axioms nextLine
#print axioms reach
#print axioms calls

end Wasm.Kind.Probe
