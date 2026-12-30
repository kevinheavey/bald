import RunForward
import WasmNames
import WasmNamesCases

/-! Three names that options ask to export: `main` has a definition, `memory` is the linker's own, and `extra` has none but may stay missing, as
all references to it are weak. All that the theorems about names assume holds for them. -/
open Aeneas Aeneas.Std Result bald_wasm_gc_roots RunForward WasmNames
open WasmNamesCases (slice)
namespace WasmNamesExample

def size (n : Str) : Nat := n.val.length
/-- The lookup tells the names by their lengths. The state says whether there was an error. -/
def lookup : names.Naming Bool where
  settled w n := ok (decide (size n = 6), w)
  definition _ n := ok (if size n = 4 then some ((1#usize, 3#usize), "main") else none)
  «export» w _ _ := ok (.Ok (), w)
  optional _ := ok false
  shared _ _ := ok false
  asker w _ := ok (.Export, w)
  weak w n := ok (decide (size n = 5), w)
  stub _ _ := ok true
  no_entry _ _ := ok ()
  no_export _ _ := ok true

theorem answers : Answers lookup (fun n => size n = 6) fun n => if size n = 4 then some (1#usize, 3#usize) else none where
  settled w n w' h := by simpa [lookup] using congrArg Prod.fst (Result.ok_injective h)
  definition w n o h := by
    rw [← Result.ok_injective h]
    split <;> rfl

theorem holds : Holds lookup False (fun _ => False) (fun _ => .Export) (fun n => size n = 5) False (· = true) where
  settled w n b w' h f := by rw [← (Prod.mk.inj (Result.ok_injective h)).2]; exact f
  «export» w r text o w' h f := by rw [← (Prod.mk.inj (Result.ok_injective h)).2]; exact f
  optional _ h := by simp [lookup] at h
  shared _ _ h := by simp [lookup] at h
  asker w n a w' h := by obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact ⟨rfl, id⟩
  weak w n b w' h := by obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact ⟨by simp, id⟩
  stub _ _ _ h := (Result.ok_injective h).symm
  no_export _ _ _ h := ⟨fun _ => (Result.ok_injective h).symm, .inr (Result.ok_injective h).symm⟩

abbrev text := alloc.string.String.Insts.CoreOpsDerefDerefStr.deref
theorem read {s : String} {l : List Std.U8} (is : s.toByteArray.data.toList.map (fun b => (⟨b.toBitVec⟩ : Std.U8)) = l) (few : l.length ≤ Std.Usize.max) : text s = ok (.from l few) := by
  subst is
  unfold text alloc.string.String.Insts.CoreOpsDerefDerefStr.deref alloc.string.String.Insts.CoreBorrowBorrowStr.borrow
  exact dite_eq_left few
theorem few {l : List Std.U8} (h : l.length ≤ 6) : l.length ≤ Std.Usize.max := by scalar_tac
theorem main_ : text "main" = ok (.from [109#u8, 97#u8, 105#u8, 110#u8] (few (by decide))) := read (by decide +kernel) _
theorem memory : text "memory" = ok (.from [109#u8, 101#u8, 109#u8, 111#u8, 114#u8, 121#u8] (few (by decide))) := read (by decide +kernel) _
theorem extra : text "extra" = ok (.from [101#u8, 120#u8, 116#u8, 114#u8, 97#u8] (few (by decide))) := read (by decide +kernel) _

theorem runs : ∃ q, names.export_names lookup false (slice ["main", "memory", "extra"]) (.new _) = ok (.Ok (), false, q) := by
  forward [lookup, slice, size, ↓main_, ↓memory, ↓extra]

/-- `main` is queued and nothing else, and all three names are in order. -/
theorem right : ∃ q : alloc.vec.Vec Ref, names.export_names lookup false (slice ["main", "memory", "extra"]) (.new _) = ok (.Ok (), false, q) ∧
    (∀ r, r ∈ q.val ↔ r = (1#usize, 3#usize)) ∧ ∀ text_ ∈ ["main", "memory", "extra"], ∀ n, text text_ = ok n →
      size n = 6 ∨ size n = 4 ∨ Excused False (fun _ => False) (fun _ => .Export) (fun n => size n = 5) False n := by
  obtain ⟨q, run⟩ := runs
  have asked : (slice ["main", "memory", "extra"]).val = ["main", "memory", "extra"] := Slice.from_val _ _
  obtain ⟨_, all, none_⟩ := names_exact answers run
  refine ⟨q, run, fun r => ⟨fun h => ?_, fun e => ?_⟩, fun s mem n h => ?_⟩
  · obtain h | ⟨_, _, n, _, found⟩ := none_ r h
    · simp [alloc.vec.Vec.new] at h
    · split at found
      · exact (Option.some.inj found).symm
      · cases found
  · subst e
    exact all "main" (by rw [asked]; simp) _ main_ (by simp [size, Slice.from_val]) _ (by simp [size, Slice.from_val])
  · obtain h | h | h := names_granted answers holds run (by decide) s (by rw [asked]; exact mem) n h
    · exact .inl h
    · refine .inr (.inl ?_)
      split at h
      · assumption
      · cases h
    · exact .inr (.inr h)

#print axioms right
end WasmNamesExample
