import CliPrefixRefines
import IteratorStream

/-! The cheap pre-scan over the raw argument list is only a filter.
It can notice a candidate later hidden by an operand or separator. -/
open Aeneas Aeneas.Std Result bald_driver_options CliNumeric
open core.iter.traits.iterator
namespace CliDriver.Extracted

set_option maxHeartbeats 1200000
attribute [local implicit_reducible] Str

def startsM (w : Str) : Bool :=
  decide ((Slice.val w).take 2 = [45#u8, 109#u8])

def possible (o : Origin) (fallback : Bool) (w : Str) : Bool :=
  if fallback then startsM w else (classify (stripGld o (stripM w))).isPe

open scan.selected_pe_override.closure.Insts
private abbrev pred := CoreOpsFunctionFnMutTupleShared3Shared4StrBool

theorem check (o : Origin) (fallback : Bool) (w : Str) (valid : AsciiEdges w) :
    pred.call_mut (fallback, origin o) w = ok (possible o fallback w, fallback, origin o) := by
  cases fallback
  · simp [CoreOpsFunctionFnMutTupleShared3Shared4StrBool.call_mut,
      CoreOpsFunctionFnTupleShared3Shared4StrBool.call, possible, candidate o w valid]
    rfl
  · simp [CoreOpsFunctionFnMutTupleShared3Shared4StrBool.call_mut,
      CoreOpsFunctionFnTupleShared3Shared4StrBool.call, possible, startsM, core.str.Str.as_bytes]
    match h : Slice.val w with
    | [] | [_] => simp; rfl
    | a :: b :: bs =>
      simp [h, Slice.index_usize]
      split
      · split
        · simp; rfl
        · rename_i h
          have miss : b ≠ 109#u8 := h
          simp [miss]; rfl
      · rename_i h
        have miss : a ≠ 45#u8 := h
        simp [miss]; rfl

theorem gate {κ : Type} [scan.Emulation κ] (o : Origin) (args : Slice Str) (fallback : Bool)
    (valid : ∀ s ∈ args.val, AsciiEdges s) :
    scan.selected_pe_override (origin o) args fallback =
      if args.val.any (possible o fallback) then scan.visible_override (origin o) args fallback else ok none := by
  obtain ⟨j, found⟩ := IteratorStream.findOn (IteratorSliceIter Str) pred (fallback, origin o) (possible o fallback)
    (IteratorStream.slice args) fun x mem => check o fallback x (valid x mem)
  simp [scan.selected_pe_override, core.slice.Slice.iter, core.slice.iter.IteratorSliceIter.any,
    Iterator.any.default, found, List.isSome_find?]

end CliDriver.Extracted
