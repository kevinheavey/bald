import PeRanked
import PeNameExample

/-! Two sections of one name that an order file lists the other way round, and one with another name between them and a third. -/
open Aeneas Aeneas.Std Result bald_pe_section_order bald_par PartialLoop
open PeNameSort (Row)
open PeRanked PeNameExample
namespace RankedExample

/-- Of the sections with number 0, which have one name, object 5 is listed first and object 3 next. -/
def rank_ (i : bald_pe_write_types.InputSectionRef) : Std.Usize := if i.object = 5#u32 then 0#usize else if i.object = 3#u32 then 1#usize else 9#usize
def ranks : core.ops.function.Fn Unit bald_pe_write_types.InputSectionRef Std.Usize := ⟨⟨⟨fun _ i => ok (rank_ i)⟩,fun f i => ok (rank_ i,f)⟩,fun _ i => ok (rank_ i)⟩

def row (object section_ : Std.U32) : Row := (⟨object,section_⟩,0#u32,ka)
def given : List Row := [row 2#u32 0#u32,row 3#u32 0#u32,row 5#u32 0#u32,row 4#u32 1#u32]
def got : List Row := [row 5#u32 0#u32,row 3#u32 0#u32,row 2#u32 0#u32,row 4#u32 1#u32]

theorem ran : Gives (rank_within_names name_ ranks (.from given (by simp [given]; scalar_tac)) () ()) fun out => Ranked (fun i => named i) (fun i => (rank_ i).val) given out.val := by
  have h := ranked_ok (nameOf := name_) (rankOf := ranks) (n := ()) (r := ()) (name' := fun i => .from (named i) (short i)) (rank' := rank_) (fun _ => rfl) (fun _ => rfl)
    (.from given (by simp [given]; scalar_tac))
  simpa only [Slice.from_val] using h

private theorem alike : ∀ run ∈ [[row 2#u32 0#u32,row 3#u32 0#u32,row 5#u32 0#u32],[row 4#u32 1#u32]], ∀ x ∈ run, ∀ y ∈ run, shared named x = shared named y := by
  have one : ∀ x ∈ [row 2#u32 0#u32,row 3#u32 0#u32,row 5#u32 0#u32], shared named x = (0,ab) := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · rfl
    rcases List.mem_cons.mp hx with rfl | hx
    · rfl
    · cases List.mem_singleton.mp hx; rfl
  intro run hr x hx y hy
  rcases List.mem_cons.mp hr with rfl | hr
  · exact (one x hx).trans (one y hy).symm
  · cases List.mem_singleton.mp hr
    cases List.mem_singleton.mp hx
    cases List.mem_singleton.mp hy
    rfl

/-- The three with one name change places. -/
theorem ranked : Ranked named (fun i => (rank_ i).val) given got := by
  refine ⟨[[row 2#u32 0#u32,row 3#u32 0#u32,row 5#u32 0#u32],[row 4#u32 1#u32]],rfl,?_,?_⟩
  · have one : StableLists.sorted (byRank fun i => (rank_ i).val) [row 2#u32 0#u32,row 3#u32 0#u32,row 5#u32 0#u32] = [row 5#u32 0#u32,row 3#u32 0#u32,row 2#u32 0#u32] := by
      simp [StableLists.sorted,List.mergeSort,List.MergeSort.Internal.splitInTwo,byRank,compareOn,rank_,row,
        show compare 9 1 = Ordering.gt from rfl,show compare 1 0 = Ordering.gt from rfl]
    rw [List.map_cons,List.map_cons,one,StableLists.sorted_same (List.pairwise_singleton _ _)]
    rfl
  · exact alike

theorem names_stay : got.map (shared named) = given.map (shared named) ∧ got.Perm given := ⟨ranked.shared_same,ranked.perm⟩

/-- Without a list nothing moves. -/
theorem unlisted : ∃ after, Ranked named (fun _ => 9) given after ∧ after = given := by
  have all : Ranked named (fun _ => 9) given ([[row 2#u32 0#u32,row 3#u32 0#u32,row 5#u32 0#u32],[row 4#u32 1#u32]].map (StableLists.sorted (byRank fun _ => 9))).flatten :=
    ⟨[[row 2#u32 0#u32,row 3#u32 0#u32,row 5#u32 0#u32],[row 4#u32 1#u32]],rfl,rfl,alike⟩
  exact ⟨_,all,all.same fun _ _ _ _ _ => rfl⟩

#print axioms ran
#print axioms names_stay
#print axioms unlisted
end RankedExample
