import CliControlCursor
import CliTrieEdge

/-! A reverse search for any possible candidate gives the exclusive
endpoint of the forward pass and the exact condition for selecting a driver. -/
open Aeneas Aeneas.Std Result bald_driver_options
namespace CliControl

def later (key : Str → Bool) (args : Slice Str) :=
  ∃ x ∈ args.val.drop 1, key x = true

structure Cut (key : Str → Bool) (args : Slice Str) (n : Std.Usize) : Prop where
  bound : n.val ≤ args.val.length
  missed : ∀ x ∈ args.val.drop n.val, key x = false
  selects : 1 < n.val ↔ later key args

theorem endpoint {F : Type} (key : Str → Bool) (args : Slice Str)
    (fn : core.ops.function.FnOnce F Std.Usize Std.Usize) (f : F)
    (succ : ∀ i, fn.call_once f i = i + 1#usize) (r : Option Std.Usize)
    (last : core.slice.iter.LastMatch key args.val r) :
    ∃ n, core.option.Option.map_or fn r 0#usize f = ok n ∧ Cut key args n := by
  cases r with
  | none =>
    refine ⟨0#usize, rfl, by simp, by simpa [core.slice.iter.LastMatch] using last, ?_⟩
    constructor
    · simp
    · rintro ⟨x, mem, hit⟩
      have miss := last x (List.mem_of_mem_drop mem)
      simp [miss] at hit
  | some i =>
    obtain ⟨xs, x, ys, shape, pos, hit, miss⟩ := last
    have inside : i.val < args.val.length := by simp [shape, pos]
    obtain ⟨n, add, value⟩ := CliTrie.returned (Usize.add_spec (x := i)
      (y := 1#usize) (by have := args.property; scalar_tac))
    change n.val = i.val + 1 at value
    refine ⟨n, by rw [core.option.Option.map_or, succ, add], by omega, ?_, ?_⟩
    · simpa [shape, value, pos, ← List.drop_drop] using miss
    · cases xs with
      | nil =>
        simp only [List.length_nil] at pos
        constructor
        · omega
        · rintro ⟨z, mem, found⟩
          have bad := miss z (by simpa [shape] using mem)
          simp [bad] at found
      | cons y xs =>
        have high : 1 < n.val := by simp only [List.length_cons] at pos; omega
        exact iff_of_true high ⟨x, by simp [shape], hit⟩

theorem trimmed (key : Str → Bool) (args : Slice Str) (n : Std.Usize) (cut : Cut key args n)
    (word : String → Str) (ws : List String) (given : args.val = ws.map word)
    (width : Driver → CliGroups.Arity) (d : Driver) :
    heads (width (if n.val ≤ 1 then .Native else d)) (key ∘ word) (ws.take n.val) =
      heads (width d) (key ∘ word) ws := by
  have miss : ∀ x ∈ ws.drop n.val, (key ∘ word) x = false := by
    intro x mem
    apply cut.missed
    rw [given, ← List.map_drop]
    exact List.mem_map_of_mem mem
  rw [← truncate (width d) _ _ _ miss]
  split
  · apply first
    simp only [List.length_take]
    omega
  · rfl

end CliControl
