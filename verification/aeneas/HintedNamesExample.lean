import HintedNames

/-! LLD mode finds `.text` by its hint twice and by its name once, and gets the sections that it gets without the cache. -/
open Aeneas Aeneas.Std Result
open bald_layout_bin_hinted
open bald_layout_script_types (OutSecs)
open HintedNames
namespace HintedNamesExample

def text : Slice Std.U8 := .from [46#u8,116#u8,101#u8,120#u8,116#u8] (by simp; scalar_tac)

/-- Every hint stands for `.text`. -/
inductive World : Type
instance : Foreign World := ⟨fun _ => ok text⟩

def start : OutSecs := ⟨false,.from [] (by simp),[],⟨[]⟩⟩
def requests : List Request := [.hinted 0#usize 6#u64 1#u32,.named text 6#u64 1#u32,.hinted 0#usize 6#u64 1#u32]

theorem example_hints : ∃ r, (do let cache ← HintedSections.new; cached requests cache start) = ok r ∧ ordinary requests start = ok r := by
  refine same_as_ordinary (fun _ _ => ⟨text,rfl⟩) requests start (fun k flags ty m => ?_) rfl (fun n i h => ?_) (by decide)
  · simp only [requests,List.mem_cons,List.not_mem_nil,or_false,reduceCtorEq,false_or,Request.hinted.injEq] at m
    rcases m with ⟨rfl,-⟩ | ⟨rfl,-⟩ <;> decide
  · simp [bound,start] at h

#print axioms example_hints
end HintedNamesExample
