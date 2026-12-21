import CliControlCut

/-! The actual Rust iterator, including the lazy driver selection, returns
exactly the wanted heads of an untruncated scan in the selected grammar. -/
open Aeneas Aeneas.Std Result CliDriver.Extracted bald_driver_options
open Aeneas.Std.core.iter.traits.iterator
namespace CliControl

variable {σ : Type} [scan.Arity σ]
variable {D P : Type} (choose : core.ops.function.FnOnce D Unit Driver)
  (want : core.ops.function.Fn P Str Bool)

abbrev groups : Groups :=
  scan.Options.Insts.CoreIterTraitsIteratorIteratorPairSharedArgStrSharedASliceSharedArgStr

abbrev predicate :=
  scan.controls.closure.Insts.CoreOpsFunctionFnMutTupleShared0Shared1StrBool choose want

abbrev project :=
  scan.controls.closure_2.Insts.CoreOpsFunctionFnMutTuplePairShared0StrShared1SliceShared2StrOptionShared3Str
    choose want

abbrev successor :=
  scan.controls.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeUsize choose want

theorem beginScan (args : Slice Str) (d : D) (p : P) (driver : Driver) (key : Str → Bool)
    (selected : later key args → choose.call_once d () = ok driver)
    (tested : ∀ x ∈ args.val, want.call p x = ok (key x)) :
    ∃ (n : Std.Usize) (s : Slice Str), Cut key args n ∧ s.val = args.val.take n.val ∧
      scan.controls choose want args d p = ok ⟨⟨s, 0#usize,
        if n.val ≤ 1 then .Native else driver⟩, p⟩ := by
  have act : ∀ x ∈ args.val, (predicate choose want).call_mut p x = ok (key x, p) := by
    intro x mem
    change (do let b ← want.call p x; ok (b,p)) = _
    simp [tested x mem]
  obtain ⟨r, after, search, last, _⟩ := core.slice.iter.IteratorSliceIter.rposition.spec
    (predicate choose want) p
    (core.slice.iter.Iter.Insts.CoreIterTraitsExact_sizeExactSizeIteratorSharedT Str)
    (core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT Str)
    key ⟨args, 0⟩ act
  obtain ⟨n, next, cut⟩ := endpoint key args (successor choose want) () (fun _ => rfl) r last
  have use : scan.control_driver choose n d = ok (if n.val ≤ 1 then .Native else driver) := by
    unfold scan.control_driver
    by_cases short : n.val ≤ 1
    · simp [short]
    · simp [short, selected (cut.selects.mp (by omega))]
  obtain ⟨s, read, eq, _⟩ := CliTrie.returned
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨n⟩ args cut.bound)
  refine ⟨n, s, cut, by simpa [List.slice] using eq, ?_⟩
  unfold predicate at search
  unfold successor at next
  simp [scan.controls, core.slice.Slice.iter, search, next, use, core.slice.index.Slice.index,
    read, start, core.iter.traits.iterator.Iterator.filter_map.default]

def Yields (args : Slice Str) (d : D) (p : P) (xs : List Str) :=
  ∃ it, scan.controls choose want args d p = ok it ∧
    (IteratorFilterMap groups (project choose want)).Yields it xs

theorem full (args : Slice Str) (d : D) (p : P) (driver : Driver) (key : Str → Bool)
    (selected : later key args → choose.call_once d () = ok driver)
    (tested : ∀ x ∈ args.val, want.call p x = ok (key x))
    (word : String → Str) (sep : ∀ x, word x = toStr "--" ↔ x = "--")
    (ws : List String) (given : args.val = ws.map word)
    (width : Driver → CliGroups.Arity)
    (counts : ∀ g, Counts word ws g (width g)) :
    Yields choose want args d p ((heads (width driver) (key ∘ word) ws).map word) := by
  obtain ⟨n, s, cut, eq, call⟩ := beginScan choose want args d p driver key selected tested
  refine ⟨_, call, ?_⟩
  rw [← trimmed key args n cut word ws given width driver]
  refine filtered groups rfl (project choose want) p key word sep _ (ws.take n.val)
    ⟨s, 0#usize, _⟩ ((counts _).restrict (List.take_subset _ _)) ?_ ?_
  · simpa [given, List.map_take] using eq
  · rintro ⟨x,vs⟩ mem
    have here : x ∈ args.val := by
      rw [given]
      rw [List.map_take] at mem
      exact List.mem_of_mem_take mem
    change (do let b ← want.call p x
               let o ← core.bool.Bool.then_some b x
               ok (o, p)) = _
    rw [tested x here]
    cases h : key x <;> simp [core.bool.Bool.then_some, keep, h]

end CliControl
