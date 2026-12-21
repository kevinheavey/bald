import CliSortedExact
import CliGnuRefines

/-! GNU PE extends the GNU vocabulary with a forward traversal of the
PE table. The mapper reads the name in each row. The two copies used
for exact-name and prefix checks start at the same position. -/
open Aeneas Aeneas.Std Result CliText CliSorted
open core.iter.traits.iterator IteratorStream

namespace CliWidths
attribute [local implicit_reducible] Str
set_option maxHeartbeats 1900000

def peKey (r : Row) : Str :=
  Slice.from (label PE_NAMES r) (by
    unfold label
    rw [List.length_take, List.length_drop]
    exact ((Nat.min_le_right _ _).trans (Nat.sub_le _ _)).trans (Slice.length_ineq _))

def peNames : List Str := PE_OPTIONS.val.map peKey

theorem peDeclared :
    peNames.map bytes = Declared.pe.map Prod.fst := by
  rw [← peTable.2]
  simp [peNames, unpack, peKey, bytes, Function.comp_def]

private abbrev project :=
  scan.pe_long_options.closure.Insts.CoreOpsFunctionFnMutTupleShared0TupleU16U8BoolShared1Str

abbrev peIter := IteratorMap (IteratorSliceIter Row) project
abbrev peCopy := core.clone.CloneMap (core.clone.CloneSliceIter Row)
  scan.pe_long_options.closure.Insts.CoreCloneClone
abbrev peStart : core.iter.adapters.map.Map (core.slice.iter.Iter Row) scan.pe_long_options.closure :=
  ⟨⟨PE_OPTIONS,0⟩,()⟩

theorem peRead : Reads peIter.next peStart peNames := by
  refine CliAbbrev.mapped _ _ _ _ (slice _) ?_
  intro r mem
  obtain ⟨w, value, eq⟩ := read PE_NAMES r (rowOk peGood mem)
  have sameKey : w = peKey r := CliText.same.mpr (by simpa [peKey, bytes] using eq)
  simp [
    scan.pe_long_options.closure.Insts.CoreOpsFunctionFnMutTupleShared0TupleU16U8BoolShared1Str.call_mut,
    value, sameKey]

theorem peClone : peCopy.clone peStart = ok peStart :=
  core.iter.adapters.map.Map.clone_eq _ _ _ rfl rfl

def peSelection (arg : Str) : Option (Str × Std.Usize) :=
  match CliAbbrev.decision arg peNames .Unknown with
  | .Ok (some key) => some (key, CliGnu.one (CliGnu.required key))
  | _ => none

theorem expanded (arg : Str) :
    bald_args_spelling.scan.expanded_arity peIter peCopy arg peStart = ok (peSelection arg) := by
  have found := CliAbbrev.search peIter peCopy peRead peClone peRead peClone peRead arg .Unknown
  unfold bald_args_spelling.scan.expanded_arity CliPrefix.scan.expanded_arity peSelection
  rw [found, bind_ok]
  rcases CliAbbrev.decision arg peNames .Unknown with (_ | key) | ⟨⟩
  · simp [core.option.Try.branch, core.option.FromResidual.from_residual]
  · simp only [core.result.Result.ok, core.option.Try.branch, bind_ok,
      CliGnu.Required.classify, Aeneas.Std.lift, CliGnu.required]
    cases CliGnu.required key <;> rfl
  · simp [core.option.Try.branch, core.option.FromResidual.from_residual]

def peAlias (w : Str) : Option Std.Usize :=
  (peSelection w).map fun p => (peExact p.1).getD p.2

theorem preferPE (w full : Str) (n : Std.Usize) (hit : peSelection w = some (full, n)) :
    peAlias w = some ((peExact full).getD n) := by
  rw [peAlias, hit]; rfl

end CliWidths
