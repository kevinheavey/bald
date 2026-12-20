import CliEmulationRefines
import CliByteBoundary

/-! A raw selector and the cheap response pre-scan must recognize the
same GNU emulation prefix. Only a joined candidate loses a leading -m.
The parser and the early pass consume one shared selector result. -/
open Aeneas Aeneas.Std Result bald_driver_options CliNumeric
namespace CliDriver.Extracted

set_option maxHeartbeats 2000000
attribute [local implicit_reducible] Str

theorem drop_edges {s : Str} (edges : AsciiEdges s) (n : Std.Usize) :
    AsciiEdges (Slice.drop s n) := by
  intro i b hit small
  simp only [Slice.getElem!_val_drop, List.getElem?_drop] at hit
  have atEnd := edges _ b hit small
  simp only [Str.boundary, Bool.or_eq_true, beq_iff_eq] at atEnd ⊢
  rw [Slice.getElem!_val_drop, List.length_drop, List.getElem?_drop, ← Nat.add_assoc]
  rcases atEnd with (bad | eq) | good
  · omega
  · exact .inl (.inr (by omega))
  · exact .inr good

def gnuPrefix (o : Origin) := o == .bfd || o == .ld

def stripGld (o : Origin) (s : Str) : Str :=
  if gnuPrefix o && decide ((Slice.val s).take 3 = [103#u8, 108#u8, 100#u8]) then
    Slice.drop s 3#usize
  else s

def stripM (s : Str) : Str :=
  if (Slice.val s).take 2 = [45#u8, 109#u8] then Slice.drop s 2#usize else s

theorem strip_edges {s : Str} (edges : AsciiEdges s) : AsciiEdges (stripM s) := by
  unfold stripM
  split
  · exact drop_edges edges _
  · exact edges

theorem spelling (o : Origin) (s : Str) (edges : AsciiEdges s) :
    scan.emulation_name (origin o) s = ok (stripGld o s) := by
  cases o <;> simp [scan.emulation_name, origin, stripGld, gnuPrefix]
  all_goals
    match hs : Slice.val s with
    | [] | [_] | [_, _] =>
      simp [core.str.Str.as_bytes, hs]
    | a :: b :: c :: bs =>
      simp [core.str.Str.as_bytes, Slice.index_usize, hs]
      split
      · split
        · split
          · have cut := edges 2 100#u8 (by simp [hs]; rfl) (by decide)
            simp [core.str.Str.split_at, cut]
            exact fun h => (h rfl rfl rfl).elim
          · rename_i h
            have miss : c ≠ 100#u8 := h
            simp [miss]
        · rename_i h
          have miss : b ≠ 108#u8 := h
          simp [miss]
      · rename_i h
        have miss : a ≠ 103#u8 := h
        simp [miss]

private theorem candidateName (o : Origin) (s : Str) (edges : AsciiEdges s) :
    scan.pe_candidate (origin o) s =
      Aeneas.Std.bind (scan.emulation_name (origin o) (stripM s)) scan.pe_emulation := by
  unfold scan.pe_candidate stripM
  match hs : Slice.val s with
  | [] | [_] => simp [core.str.Str.as_bytes, UScalar.le_equiv, hs]
  | a :: b :: bs =>
    simp [core.str.Str.as_bytes, UScalar.le_equiv, Slice.index_usize, hs]
    split
    · split
      · have cut := edges 1 109#u8 (by simp [hs]; rfl) (by decide)
        simp [core.str.Str.split_at, cut]
        rfl
      · rename_i h
        have miss : b ≠ 109#u8 := h
        simp [miss]
    · rename_i h
      have miss : a ≠ 45#u8 := h
      simp [miss]

/-- Check the filter on every word, including filenames and flag values.
Candidate status alone does not make the word a visible selector. -/
theorem candidate (o : Origin) (s : Str) (edges : AsciiEdges s) :
    scan.pe_candidate (origin o) s = ok (classify (stripGld o (stripM s))).isPe := by
  rw [candidateName o s edges, spelling o _ (strip_edges edges), bind_ok, (emulation _).1]

variable {α : Type} [scan.Emulation α]

theorem normalized (o : Origin) (args : Slice Str) (fallback : Bool) (winner : Option Str)
    (raw : scan.selected_pe_override (origin o) args fallback = ok winner)
    (valid : ∀ s ∈ winner, AsciiEdges s) :
    scan.selected_emulation (origin o) args fallback = ok (winner.map (stripGld o)) := by
  cases winner with
  | none => simp [scan.selected_emulation, raw]
  | some s => simp [scan.selected_emulation, raw, spelling o s (valid s rfl)]

@[instance_reducible] def common : bald_args_pe_gnu.Resolve α where
  choose p args d := scan.selected_emulation (match p with
    | .Native => .Native | .Gnu => .Gnu | .Ld => .Ld
    | .Elf => .Elf | .Macho => .Macho | .Coff => .Coff) args d

/-- Connect the parser's import to the scanner Rust definition. Both
results follow from one raw winner, including a missing selector. -/
theorem together (o : Origin) (args : Slice Str) (fallback : Target) (winner : Option Str)
    (raw : scan.selected_pe_override (origin o) args fallback.isPe = ok winner)
    (valid : ∀ s ∈ winner, AsciiEdges s) :
    let _ : bald_args_pe_gnu.Resolve α := common
    let t := ((winner.map (stripGld o)).map classify).getD fallback
    scan.select_pe (origin o) args fallback.isPe = ok t.isPe ∧
    (personality fallback).overridden (program o) args = ok (personality t) ∧
    (personality t).is_pe = ok t.isPe := by
  let _ : bald_args_pe_gnu.Resolve α := common
  have selected := normalized o args _ _ raw valid
  apply agree o args fallback _ selected
  cases o <;> exact selected

end CliDriver.Extracted
