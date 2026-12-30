import PeListed

/-! Sections 1, 2 and 4 of an object, and two folded ones: section 2, and one behind them. Section 1 has a long name. -/
open Aeneas Aeneas.Std Result bald_pe_section_discovery PartialLoop
open PeListed
open bald_pe_write_types (InputSectionRef)
namespace ListedExample

def at_ (i : Std.U32) : InputSectionRef := ⟨0#u32,i⟩
def folded : List (InputSectionRef × InputSectionRef) := [(at_ 2#u32,at_ 1#u32),(at_ 7#u32,at_ 1#u32)]
def first : (InputSectionRef × bald_pe_write_types.OutputSectionId × Std.U64) × Bool := ((at_ 1#u32,0#u32,7#u64),true)
def second : (InputSectionRef × bald_pe_write_types.OutputSectionId × Std.U64) × Bool := ((at_ 2#u32,0#u32,6#u64),true)
def last : InputSectionRef × bald_pe_write_types.OutputSectionId × Std.U64 := (at_ 4#u32,1#u32,5#u64)

/-- What there is after sections 1 and 2. -/
def before : Listed := ⟨.from [(at_ 7#u32,at_ 1#u32)] (by simp; scalar_tac),.from [first.1] (by simp; scalar_tac),.from [7#u64] (by simp; scalar_tac)⟩

theorem lists : Lists folded [first,second] before := by
  have ne : at_ 1#u32 ≠ at_ 2#u32 ∧ at_ 1#u32 ≠ at_ 7#u32 := by simp [at_]
  refine ⟨?_,?_,[(at_ 2#u32,at_ 1#u32)],rfl,?_⟩
  · simp [before,first,second,folded,ne.1,ne.2]
  · intro c hc long no
    rcases List.mem_cons.mp hc with rfl | hc
    · simp [before,first]
    · cases List.mem_singleton.mp hc
      exact absurd (by simp [folded,second]) no
  · intro g hg
    cases List.mem_singleton.mp hg
    exact ⟨second,by simp,Before.irrefl _⟩

theorem added : Gives (before.add last false) (Lists folded ([first,second]++[(last,false)])) :=
  add_ok (by simp [folded,Before,at_]) lists last false (by simp [first,second,last,Before,at_])

theorem in_order : (before.contributions.val.map (·.1)).Pairwise Before := lists.ordered (by simp [first,second,Before,at_])

/-- Two sections of one object and one of the next, which a sort moves to the front. -/
def second_ : InputSectionRef := ⟨1#u32,1#u32⟩
theorem all : [[at_ 1#u32,at_ 4#u32],[second_]].flatten.Pairwise Before :=
  all_ordered (first := 0) (by simp [Before,at_,second_]) fun o l h i m => by
    match o with
    | 0 => cases h; simp [at_] at m; rcases m with rfl | rfl <;> rfl
    | 1 => cases h; simp at m; subst m; rfl
    | o+2 => cases h

theorem apart : 1 = 1 :=
  once all (sorted := [second_,at_ 1#u32,at_ 4#u32]) (List.perm_append_comm (l₁ := [second_]) (l₂ := [at_ 1#u32,at_ 4#u32])) (i := 1) (j := 1) (by simp) (by simp) rfl

#print axioms apart
#print axioms added
#print axioms in_order
end ListedExample
