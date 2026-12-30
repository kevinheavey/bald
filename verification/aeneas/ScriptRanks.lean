import Straight
import InputRank

/-! The ranks of the files that a linker script names. Later stages search archives of one rank
together, so the entries of one GROUP must share a rank and all others must not. -/
open Aeneas Aeneas.Std Result bald_input_rank
namespace ScriptRanks

/-- Outside a group, an entry takes a new rank unless it continues the GROUP before it. -/
theorem next_exact (s : EntryRanks) (alone : s.outer = none) (g last : Std.U32) (room : last.val + 2 ≤ Std.U32.max) :
    ∃ r, s.next g last = ok (some r,⟨none,g⟩,r) ∧ r.val = if g = s.group ∧ g ≠ 0#u32 then last.val else last.val + 2 := by
  obtain ⟨outer,group⟩ := s
  cases alone
  have sum := Std.U32.checked_add_bv_spec last 2#u32
  cases e : Std.U32.checked_add last 2#u32 with
  | none =>
    rw [e] at sum
    change _ < _ + 2 at sum
    omega
  | some x =>
    rw [e] at sum
    have value : x.val = last.val + 2 := sum.2.1
    unfold EntryRanks.next
    simp only [core.option.Option.is_some,Option.isSome_none,Bool.false_eq_true,ite_false,lift,bind_ok,e,core.option.Try.branch]
    by_cases z : g = 0#u32
    · exact ⟨x,by simp [z],by simp [z,value]⟩
    · by_cases same : g = group
      · subst same
        exact ⟨last,by simp [z],by simp [z]⟩
      · exact ⟨x,by simp [z,same],by simp [same,value]⟩

/-- In a group, all entries take the rank of their script. -/
theorem next_outer (s : EntryRanks) {r : Std.U32} (inside : s.outer = some r) (g last : Std.U32) :
    s.next g last = ok (some r,{s with group := g},last) := by
  unfold EntryRanks.next
  simp [core.option.Option.is_some,inside]

/-- The ranks of these entries, which have the numbers of their GROUPs. None of them is a script. -/
inductive Runs : EntryRanks → Std.U32 → List Std.U32 → List Std.U32 → Prop
  | nil {s last} : Runs s last [] []
  | cons {s t last last' g gs r rs} : EntryRanks.next s g last = ok (some r,t,last') → Runs t last' gs rs → Runs s last (g::gs) (r::rs)

/-- Neighbours share a rank exactly if they are in the same GROUP, and otherwise the second comes later. -/
def Alike (a b : Std.U32 × Std.U32) : Prop := if b.1 = a.1 ∧ b.1 ≠ 0#u32 then b.2 = a.2 else a.2.val < b.2.val

private theorem alike (gs : List Std.U32) : ∀ (p last : Std.U32), last.val + 2 * gs.length ≤ Std.U32.max →
    ∃ rs, Runs ⟨none,p⟩ last gs rs ∧ rs.length = gs.length ∧ List.IsChain Alike ((p,last)::gs.zip rs) := by
  induction gs with
  | nil => exact fun _ _ _ => ⟨[],.nil,rfl,by simp⟩
  | cons g gs ih =>
    intro p last room
    rw [List.length_cons] at room
    obtain ⟨r,run,value⟩ := next_exact ⟨none,p⟩ rfl g last (by omega)
    obtain ⟨rs,more,len,chain⟩ := ih g r (by rw [value]; split <;> omega)
    refine ⟨r::rs,.cons run more,by simp [len],?_⟩
    rw [List.zip_cons_cons,List.isChain_cons_cons]
    refine ⟨?_,chain⟩
    unfold Alike
    by_cases c : g = p ∧ g ≠ 0#u32
    · rw [ite_eq_left c] at value ⊢
      exact UScalar.eq_of_val_eq value
    · rw [ite_eq_right c] at value ⊢
      change last.val < r.val
      omega

/-- **The entries of a script outside a group.** They get ranks after `last`, and the entries of one
GROUP make up exactly one rank. -/
theorem ranks_alike (gs : List Std.U32) (last : Std.U32) (room : last.val + 2 * gs.length ≤ Std.U32.max) :
    ∃ rs, Runs ⟨none,0#u32⟩ last gs rs ∧ rs.length = gs.length ∧ List.IsChain Alike (gs.zip rs) ∧
      ∀ r, rs.head? = some r → last.val < r.val := by
  obtain ⟨rs,run,len,chain⟩ := alike gs 0#u32 last room
  refine ⟨rs,run,len,chain.tail,fun r h => ?_⟩
  cases gs with
  | nil =>
    cases rs with
    | nil => cases h
    | cons => cases len
  | cons g gs =>
    cases rs with
    | nil => cases h
    | cons x rs =>
      cases h
      have first := (List.isChain_cons_cons.mp chain).1
      unfold Alike at first
      rw [ite_eq_right (fun c : g = 0#u32 ∧ g ≠ 0#u32 => c.2 c.1)] at first
      exact first

/-- An archive in a GROUP whose script has rank 4. -/
theorem in_group : EntryRanks.next ⟨some 4#u32,0#u32⟩ 1#u32 6#u32 = ok (some 4#u32,⟨some 4#u32,1#u32⟩,6#u32) := next_outer ⟨some 4#u32,0#u32⟩ rfl 1#u32 6#u32

#print axioms next_exact
#print axioms next_outer
#print axioms ranks_alike
end ScriptRanks
