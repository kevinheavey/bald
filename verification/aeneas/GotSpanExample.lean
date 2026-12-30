import GotSpan
import LoopRounds
import GotStoresExample

/-! The program of `GotStoresExample`, but with `t` in a shared library. Its GOT has one word, for the distance of `t` from the thread pointer. -/
open Aeneas Aeneas.Std Result bald_output_content_tables bald_output_content_tables.bald_got_key bald_output_content_tables.bald_got_types GotStoresExample
namespace GotSpanExample
-- Each overflow mode uses one of two tactics.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- Name 1 is the variable of another file. -/
def bound_ : GotTarget → Bool
  | .Global g => g = 1#u32
  | _ => false

def asks : core.ops.function.Fn Unit GotTarget Bool where
  FnMutInst := {FnOnceInst := ⟨fun _ t => ok (bound_ t)⟩, call_mut := fun u t => ok (bound_ t,u)}
  call := fun _ t => ok (bound_ t)

def slots_ : GotStores.Slots Unit := {slots with
  flags := .from [0#u8,1#u8] (by scalar_tac)
  table := {slots.table with entries := .from [(.TpOff (.Global 1#u32),0#u64)] (by scalar_tac), word := 8#u64}}

/-- One step of a run whose result is known. -/
theorem then_ {α β : Type} {x : Result α} {a : α} {f : α → Result β} {y : Result β} (h : x = ok a) (g : f a = y) : (do let z ← x; f z) = y := by rw [h,bind_ok]; exact g

/-- The entry of the table. -/
def entry : GotEntry × Std.U64 := (.TpOff (.Global 1#u32),0#u64)
def rows : Slice (GotEntry × Std.U64) := alloc.vec.Vec.deref slots_.table.entries

theorem rows_are : rows.val = [entry] := by simp [rows,slots_,entry,alloc.vec.Vec.deref]

theorem tested : (GotTable.thread_offset_span.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared1PairGotEntryU64Bool asks).call_mut ((),0#u64,slots_.table) (0#usize,entry) =
    ok (true,((),0#u64,slots_.table)) := by
  obtain ⟨z,times,wraps,zero⟩ := Straight.times64 (UScalar.cast .U64 0#usize) slots_.table.word (by simp)
  have zero : z.val = 0 := by simpa using zero
  have same : (0#u64 : Std.U64) = core.num.U64.wrapping_add 0#u64 z := UScalar.eq_of_val_eq (by simp [zero])
  unfold GotTable.thread_offset_span.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared1PairGotEntryU64Bool
    GotTable.thread_offset_span.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared1PairGotEntryU64Bool.call_mut
  refine then_ (a := true) (then_ (a := true) (by simp [asks,bound_]) rfl) (then_ (a := UScalar.cast .U64 0#usize) rfl (then_ (a := z) ?_ (then_ (a := 0#u64) (congrArg ok same.symm) ?_)))
  · first | exact times | exact congrArg ok wraps
  · rfl

/-- **Bald finds that the loader fills the whole table**, and it has no number for the word. -/
theorem skipped : slots_.table.thread_offset_span asks () = ok (some (0#u64,1#usize)) ∧ GotStores.Gives slots_ (.TpOff (.Global 1#u32)) none none := by
  have run : slots_.table.thread_offset_span asks () = ok (some (0#u64,1#usize)) := by
    obtain ⟨one,plus,_⟩ := Straight.plusSize 0#usize 1#usize (by scalar_tac)
    unfold GotTable.thread_offset_span
    refine then_ (a := some entry) rfl ?_
    refine then_ (a := .Continue entry) rfl ?_
    refine then_ (a := ⟨rows,0⟩) rfl ?_
    refine then_ (a := ⟨⟨rows,0⟩,0#usize⟩) rfl ?_
    refine then_ (a := (true,⟨⟨rows,1⟩,one⟩)) ?_ ?_
    swap
    · have one : slots_.table.entries.len = 1#usize := UScalar.eq_of_val_eq (by simp [slots_])
      show core.bool.Bool.then_some true (0#u64,slots_.table.entries.len) = _
      rw [one]
      rfl
    unfold core.iter.traits.iterator.Iterator.all.default core.iter.traits.iterator.Iterator.find.default
    refine then_ (a := (none,⟨⟨rows,1⟩,one⟩)) ((LoopRounds.more (y := (⟨⟨rows,1⟩,one⟩,((),0#u64,slots_.table))) ?_).trans (LoopRounds.last ?_)) rfl
    · exact then_ (a := (some (0#usize,entry),⟨⟨rows,1⟩,one⟩)) (then_ (LoopRounds.item rows 0 entry [] rows_are).1 (then_ plus rfl)) (then_ (a := (false,((),0#u64,slots_.table))) (then_ tested rfl) rfl)
    · exact then_ (a := (none,⟨⟨rows,1⟩,one⟩)) (then_ (LoopRounds.noItem rows 1 (by rw [rows_are]; rfl)) rfl) rfl
  refine ⟨run,GotSpan.span_left run (fun t yes => .inr ?_) entry (by simp [slots_,entry])⟩
  have : t = .Global 1#u32 := by cases t <;> simp_all [asks,bound_]
  subst this
  exact ⟨1#u8,by simp [slots_],by simp⟩

#print axioms skipped
end GotSpanExample
