import DriverInputGroupsRanks
import DriverInputGroupsCaller

namespace LinkReference.Equivalence.DriverProductionRoot.Groups
open Aeneas Aeneas.Std Result bald_input_rank

/-- RawGroup::One has bias zero and last_rank zero. Record *all*
returned options, including overflow, without testing the shift. -/
def record (acc : Renumber × List (Option Std.U32)) (r : Std.U32) :
    Result (Renumber × List (Option Std.U32)) := do
  let (shift,t) ← acc.1.place r 0#u32
  ok (t,shift :: acc.2)

private theorem zeroStep (s : Renumber) (r : Std.U32) (z : s.shift = 0#u32)
    (space : s.next.val ≤ r.val) (small : r.val ≤ 65536) :
    ∃ t, s.place r 0#u32 = ok (some 0#u32,t) ∧ t.shift = 0#u32 ∧
      t.next.val = r.val + 2 := by
  obtain ⟨d,t,_,least,run⟩ := InputRanks.place_least s r 0#u32
  have first := least 0 ⟨by simp [z],fun _ => by simpa using space⟩
  have dz : d = 0 := by omega
  rw [ite_eq_left (by simp [U32.max_eq,dz]; omega)] at run
  obtain ⟨v,h,value,shift,_,count⟩ := run
  have vz : v = 0#u32 := by scalar_tac
  rw [vz] at h shift
  exact ⟨t,h,shift,by simpa [dz] using count⟩

/-- Every direct prefix, including the prefix before a failure. A
later group cannot force an earlier unit to be copied by shifted. -/
theorem unshifted (rs : List Std.U32)
    (atSlot : ∀ i (h : i < rs.length), rs[i].val = 1024 * (i+1) ∧ rs[i].val ≤ 65536)
    (n : Nat) (hn : n ≤ rs.length) :
    ∃ t, (rs.take n).foldlM record (⟨0#u32,0#u32,none⟩,[]) =
      ok (t,List.replicate n (some 0#u32)) ∧ t.shift = 0#u32 ∧
      t.next.val ≤ 1024 * (n+1) := by
  induction n with
  | zero => exact ⟨⟨0#u32,0#u32,none⟩,rfl,rfl,by simp⟩
  | succ n ih =>
    obtain ⟨s,prior,z,space⟩ := ih (by omega)
    have lt : n < rs.length := hn
    obtain ⟨eq,small⟩ := atSlot n lt
    obtain ⟨t,run,shift,count⟩ := zeroStep s rs[n] z (by rw [eq]; exact space) small
    refine ⟨t,?_,shift,by omega⟩
    rw [List.take_succ_eq_append_getElem lt,List.foldlM_append,prior]
    simp [record,run,List.replicate_succ]

#print axioms unshifted
end LinkReference.Equivalence.DriverProductionRoot.Groups
