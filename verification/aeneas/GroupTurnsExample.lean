import GroupTurns
import LoadRanksCases
import EvaluateSorts

/-! An object needs the second member of an archive, and that one the first. Both members have COMDAT groups. Bald's files are in the order of
the archive, but the second member's groups come first, because it was loaded first. -/
open Aeneas Aeneas.Std Result bald_resolve_load_order
namespace GroupTurnsExample
open LoadRanksCases LinkResolve
open BaldStage (Match InOrder Grouped)

def define (k : Nat) : Defn := ⟨k,0,0,1,0,0,none⟩
def user : Object := ⟨[],[],[],some 0,[],[],[],[⟨1,false⟩],{}⟩
def late : Object := ⟨[⟨3,[]⟩],[define 2],[],some 1,[],[],[],[],{}⟩
def early : Object := ⟨[⟨3,[]⟩],[define 1],[],some 2,[],[],[],[⟨2,false⟩],{}⟩
def input : Input := ⟨[user],[late,early],.gnu⟩
theorem selected : select input = [user,early,late] := by decide +kernel

/-- Bald's files are the inputs 0 to 2. -/
def same : Match := ⟨[0,1,2],none,fun _ i => i,fun _ i => i⟩
def files : Slice (bald_input_types.ObjectFile (σ := Unit)) := list [file 0#u32 [],file 2147483651#u32 [group],file 2147483649#u32 [group]]
def origins : List bald_output_apply_types.bald_input_origin.Origin := [⟨0#u32,0#u32,0#u32⟩,⟨0#u32,0#u32,2147483651#u32⟩,⟨0#u32,0#u32,2147483649#u32⟩]
run_def turns_ : group_files files

theorem objects (a : Nat) (o : Object) : same.object input a = some o ↔ (a = 0 ∧ o = user) ∨ (a = 1 ∧ o = late) ∨ (a = 2 ∧ o = early) := by
  match a with
  | 0 => rw [show same.object input 0 = some user by decide +kernel]; simp [eq_comm]
  | 1 => rw [show same.object input 1 = some late by decide +kernel]; simp [eq_comm]
  | 2 => rw [show same.object input 2 = some early by decide +kernel]; simp [eq_comm]
  | _+3 => simp [Match.object,same]
theorem grouped (a : Nat) : Grouped same input a ↔ a = 1 ∨ a = 2 := by
  unfold Grouped
  simp only [objects]
  constructor
  · rintro ⟨_,⟨_,rfl⟩ | ⟨h,_⟩ | ⟨h,_⟩,no⟩
    · simp [user] at no
    · exact .inl h
    · exact .inr h
  · rintro (rfl | rfl)
    · exact ⟨late,by simp,by simp [late]⟩
    · exact ⟨early,by simp,by simp [early]⟩

theorem third : bald_output_apply_types.bald_input_origin.Origin.impl.extraction_order ⟨0#u32,0#u32,2147483651#u32⟩ = ok 3#u32 := by run_ok
theorem first : bald_output_apply_types.bald_input_origin.Origin.impl.extraction_order ⟨0#u32,0#u32,2147483649#u32⟩ = ok 1#u32 := by run_ok
theorem before : bald_output_apply_types.bald_input_origin.Origin.loaded_before ⟨0#u32,0#u32,2147483649#u32⟩ ⟨0#u32,0#u32,2147483651#u32⟩ = ok true := by run_ok
theorem unranked : bald_output_apply_types.bald_input_origin.Origin.load_order ⟨0#u32,0#u32,0#u32⟩ = ok 0#u32 := by run_ok

theorem ordered : InOrder same input origins where
  length := rfl
  pairs a b x y lt hx hy rival := by
    have : a = 1 ∧ b = 2 := by
      have hb : b < 3 := (List.getElem?_eq_some_iff.mp hy).1
      rcases rival with ⟨g,_⟩ | ⟨o,_,ho,_,d,hd,_,_,_,weak,_⟩
      · rcases (grouped a).mp g with rfl | rfl <;> omega
      · rcases (objects a o).mp ho with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩
        · simp [user] at hd
        all_goals
          simp only [late,early,List.mem_singleton] at hd
          subst hd
          cases weak
    obtain ⟨rfl,rfl⟩ := this
    cases hx; cases hy
    exact ⟨true,before,by rw [show same.turn input 2 = 1 by decide +kernel,show same.turn input 1 = 2 by decide +kernel]; decide⟩
  eager _ a b x y n k lt g hx hy _ hk _ := by
    rcases (grouped b).mp g with rfl | rfl <;> cases hy
    · obtain rfl : 3#u32 = k := by simpa using third.symm.trans hk
      decide
    · obtain rfl : 1#u32 = k := by simpa using first.symm.trans hk
      decide
  whole x m n k hn zero hk no := by
    simp only [origins,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl | rfl
    · obtain rfl : 0#u32 = k := by simpa using unranked.symm.trans hk
      exact absurd rfl no
    · obtain rfl : 3#u32 = n := by simpa using third.symm.trans hn
      cases zero
    · obtain rfl : 1#u32 = n := by simpa using first.symm.trans hn
      cases zero

/-- **The groups of the second member come before those of the first**, as in the reference. -/
theorem second_first : taken 3 turns_ = [0,2,1] ∧ (by classical exact
    ((taken 3 turns_).filter fun a => decide (Grouped same input a)).Pairwise fun a b => same.turn input a ≤ same.turn input b) := by
  refine ⟨by decide,group_turns (files := files) turns__run ordered rfl ?_⟩
  intro a f at_ g
  rcases (grouped a).mp g with rfl | rfl <;> cases at_ <;> exact .inl (by simp [file,group])

#print axioms second_first
end GroupTurnsExample
