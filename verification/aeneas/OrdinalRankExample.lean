import OrdinalRanks
import Evaluate

/-! Four items with the ordinals 65, 2, 0 and 64 of 66, so with marks in two words. -/
open Aeneas Aeneas.Std Result bald_parallel_write
namespace OrdinalRankExample
open OrdinalRanks

def ordinals : List Std.Usize := [65#usize,2#usize,0#usize,64#usize]
def words : Slice Std.U64 := .from [5#u64,3#u64] (by simp; scalar_tac)
def counts : Slice Std.Usize := .from [2#usize,2#usize] (by simp; scalar_tac)

theorem words_ : words.val = [5#u64,3#u64] := Slice.from_val _ _
theorem held_ : held [5#u64,3#u64] = [0,2,64,65] := by decide +kernel
theorem sum_ : pops [5#u64,3#u64] = 4 := by rw [← held_count,held_]; rfl
theorem small : ∀ o ∈ ordinals, o.val < 64*2 := by simp [ordinals]

theorem painted : ordinals.foldl paint (List.replicate 2 0#u64) = [5#u64,3#u64] := by
  have a : ordinal_mark 65#usize = ok (1#usize,2#u64) := by run_ok
  have b : ordinal_mark 2#usize = ok (0#usize,4#u64) := by run_ok
  have c : ordinal_mark 0#usize = ok (0#usize,1#u64) := by run_ok
  have d : ordinal_mark 64#usize = ok (1#usize,1#u64) := by run_ok
  simp only [ordinals,List.foldl_cons,List.foldl_nil,paint,a,b,c,d,Result.match.ok]
  decide +kernel

/-- **Each item has its own slot**, the words begin at the ranks 0 and 2, and the item with ordinal 65 comes last. -/
theorem items_ranked :
    (ordinals.map fun o => prior words.val o.val).Perm [0,1,2,3] ∧
    (∃ starts total r, ordinal_starts 1#usize words counts = ok (starts,total) ∧ starts.val.map (·.val) = [0,2] ∧ total.val = 4 ∧ ordinal_rank words starts.slice 65#usize = ok r ∧ r.val = 3) ∧
    validate_ordinals words 4#usize 4#usize 66#usize = ok (.Ok ()) := by
  have room : 4 ≤ Usize.max := by scalar_tac
  refine ⟨?_,?_,?_⟩
  · have := every_slot_once 2 ordinals small (by decide)
    rw [painted] at this
    rw [words_]; exact this
  · have blocked : Blocked 1 words.val counts.val := by
      rw [words_,show counts.val = [2#usize,2#usize] from Slice.from_val _ _]
      exact .cons (by simp) (by decide +kernel) (.cons (by simp) (by decide +kernel) .nil)
    obtain ⟨starts,total,run,begins,all⟩ := starts_exact 1#usize words counts (by decide) blocked (by rw [words_,sum_]; exact room)
    obtain ⟨r,rank,is⟩ := rank_exact words starts.slice 65#usize (by rw [words_]; decide) begins (by rw [words_,sum_]; exact room)
    exact ⟨starts,total,r,run,begins.trans (by rw [words_]; decide +kernel),all.trans (by rw [words_,held_]; rfl),rank,is.trans (by rw [words_]; decide +kernel)⟩
  · obtain ⟨r,run,is⟩ := validate_exact 2 ordinals small words 4#usize 4#usize 66#usize (by rw [painted,words_]) (by decide) (by rw [words_,held_]; rfl) rfl
    rw [run,is.2 ⟨by decide,by simp [ordinals]⟩]

#print axioms items_ranked
end OrdinalRankExample
