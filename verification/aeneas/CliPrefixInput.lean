import CliPrefixScan
import CliPrefixTable

/-! The two adapters in gnu_name read the compiled rows in declaration
order followed by exactly the extra names supplied by the driver. -/
open Aeneas Aeneas.Std Result CliText CliPrefix
open core.iter.traits.iterator IteratorStream
namespace CliAbbrev

attribute [local implicit_reducible] Str
set_option maxHeartbeats 2200000

theorem mapped {I S B P : Type} (it : Iterator I S) (f : core.ops.function.FnMut P S B)
    (p : P) (g : S → B) {i xs} (input : Reads it.next i xs)
    (call : ∀ x ∈ xs, f.call_mut p x = ok (g x,p)) :
    Reads (IteratorMap it f).next ⟨i,p⟩ (xs.map g) := by
  induction input with
  | @nil i j stop =>
    apply Reads.nil (j := ⟨j,p⟩)
    change core.iter.adapters.map.Map.next _ _ _ = _
    simp [core.iter.adapters.map.Map.next, stop]
  | @cons i j x xs h _ ih =>
    rw [List.map_cons]
    refine Reads.cons ?_ (ih fun y m => call y (List.mem_cons_of_mem x m))
    change core.iter.adapters.map.Map.next _ _ _ = _
    simp [core.iter.adapters.map.Map.next, h, call x List.mem_cons_self]

def supplied (e : Entry) : Word := (e.1, some e.2)
def additional (s : Str) : Word := (s, none)

def vocabulary (xs : List Str) : List Word :=
  declared.map supplied ++ xs.map additional

variable {I : Type} (it : Iterator I Str) (cl : core.clone.Clone I)

abbrev decode :=
  gnu_name.closure.Insts.CoreOpsFunctionFnMutTupleShared1TupleU16U8U16PairShared2StrOptionU16 it cl
abbrev tag := gnu_name.additional.closure.Insts.CoreOpsFunctionFnMutTupleTPairTOptionU16 it

theorem row (r : Row) (mem : r ∈ GNU_LONG_OPTIONS.val) :
    (decode it cl).call_mut () r = ok (supplied (unpack r), ()) := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp catalogue.1 r mem)
  rcases r with ⟨start, len, id⟩
  have first : Str.boundary GNU_OPTION_NAMES start.val := a
  have second : Str.boundary (Slice.drop GNU_OPTION_NAMES
      (core.convert.num.FromUsizeU16.from start)) len.val := by
    simpa [rest, bytes, Slice.drop] using b
  simp only [
    gnu_name.closure.Insts.CoreOpsFunctionFnMutTupleShared1TupleU16U8U16PairShared2StrOptionU16.call_mut,
    Aeneas.Std.lift, core.str.Str.split_at, first, second, ↓reduceIte, bind_ok, uncurry,
    core.convert.num.FromUsizeU16.from_val_eq, core.convert.num.FromUsizeU8.from_val_eq]
  simp [supplied, unpack, bytes, rest, Slice.drop]

abbrev builtins := IteratorMap (IteratorSliceIter Row) (decode it cl)
abbrev extensions := IteratorMap it (tag it)

theorem words {i xs} (input : Reads it.next i xs) :
    Reads (IteratorChain (builtins it cl) (extensions it)).next
      ⟨some ⟨⟨GNU_LONG_OPTIONS,0⟩,()⟩,⟨i,()⟩⟩ (vocabulary xs) := by
  unfold vocabulary
  refine chain (builtins it cl) (extensions it) ?_ ?_
  · rw [← catalogue.2, List.map_map]
    exact mapped _ _ _ _ (slice _) (row it cl)
  · exact mapped it _ _ additional input (by intros; rfl)

end CliAbbrev
