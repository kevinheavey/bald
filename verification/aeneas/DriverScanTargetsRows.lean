import BaldStageTables
import BaldStage
import RelocScanX8664
import Straight

/-! The x86 scan extraction leaves the raw pointer and its two methods
foreign. Connect them at the level of the whole placement slice. The
offset is deliberately invisible to the scanner, even during layout. -/
open Aeneas Aeneas.Std Result bald_reloc_scan_x86_64
namespace LinkReference.Equivalence.DriverScanTargets
open bald_layout_placement

abbrev Row := SharedTypes.bald_layout_placement.Placement
abbrev Rows := Slice Row
abbrev Output := SharedTypes.bald_layout_merge_types.OutputSection

def range (rows : Rows) : Result (core.ops.range.Range Std.Usize) :=
  ok ⟨0#usize,rows.len⟩

def read (rows : Rows) (i : Std.Usize) : Result (Option Std.U32) := do
  if i ≥ rows.len then ok none
  else
    let row ← Slice.index_usize rows i
    ok (some row.out_sec)

theorem read_exact (rows : Rows) (i : Std.Usize) :
    read rows i = ok (rows.val[i.val]?.map (·.out_sec)) := by
  unfold read
  split
  · next h =>
    have high : rows.val.length ≤ i.val := h
    rw [List.getElem?_eq_none high]
    rfl
  · next h =>
    have low : i.val < rows.val.length := Nat.lt_of_not_ge h
    rw [Slice.index_usize,Slice.getElem?_Usize_eq,List.getElem?_eq_getElem low]
    simp only [bind_ok,Option.map_some]

/-- A global link for the two opaque functions, including out-of-bounds
accesses. The unsafe pointer projection itself is outside the extraction. -/
structure Access (σ : Type) [Foreign σ] [Calls σ] where
  view : ScanTargets (σ := σ) → Rows
  bounds : ∀ t, ScanTargets.indices (σ := σ) t = range (view t)
  lookup : ∀ t, ScanTargets.get (σ := σ) t = read (view t)

variable {σ : Type} [Foreign σ]

/-- Supply the two foreign functions to the translation for an arbitrary
environment of other calls. A handle identifies a whole slice. -/
abbrev install (base : Calls σ) (view : ScanTargets (σ := σ) → Rows) : Calls σ :=
  { base with function29 := fun t => range (view t), function30 := fun t => read (view t) }

def installed (base : Calls σ) (view : ScanTargets (σ := σ) → Rows) :
    @Access σ _ (install base view) :=
  @Access.mk σ _ (install base view) view (fun _ => rfl) (fun _ => rfl)

variable [Calls σ]

theorem indices (a : Access σ) (t : ScanTargets (σ := σ)) :
    ScanTargets.indices t = ok ⟨0#usize,(a.view t).len⟩ ∧
    (a.view t).len.val = (a.view t).val.length := ⟨a.bounds t,by simp⟩

theorem get (a : Access σ) (t : ScanTargets (σ := σ)) (i : Std.Usize) :
    ScanTargets.get t i = ok ((a.view t).val[i.val]?.map (·.out_sec)) := by
  rw [a.lookup,read_exact]

theorem outside (a : Access σ) (t : ScanTargets (σ := σ)) (i : Std.Usize) :
    ScanTargets.get t i = ok none ↔ (a.view t).val.length ≤ i.val := by
  rw [get a]
  simp

/-- Concurrent changes to offsets need no synchronization of their values
between the two tables. -/
theorem stable (r s : Rows) (same : r.val.map (·.out_sec) = s.val.map (·.out_sec)) :
    range r = range s ∧ read r = read s := by
  have lengths : r.len = s.len := UScalar.eq_of_val_eq (by
    simpa using congrArg List.length same)
  refine ⟨by rw [range,range,lengths],funext fun i => ?_⟩
  rw [read_exact,read_exact,← List.getElem?_map,← List.getElem?_map,same]

/-- What was stored. The whole-section case names an existing output
by its actual slot, before the scan's complement and usize cast. -/
inductive Stored (s : BaldStage.Sections) (t : Std.U32) : Prop
  | drop : t = 0#u32 → Stored s t
  | merge : t = 2#u32 → Stored s t
  | whole (id : Std.U32) : id.val < s.outputs.length → id.val < 2^32 - 3 →
      t.val + id.val = 2^32 - 1 → Stored s t

theorem no_frame {s t} (stored : Stored s t) : t ≠ 1#u32 := by
  cases stored with
  | drop h | merge h => rw [h]; decide
  | whole id _ small sum =>
    intro one
    rw [one] at sum
    change 1 + id.val = _ at sum
    omega

/-- Both placement decoders reach the same slot. In checked builds
output_index first asserts that output_section succeeds. -/
theorem decode {s t} (stored : Stored s t) (drop : t ≠ 0#u32) (merge : t ≠ 2#u32) :
    ∃ (index : Std.Usize) (out : Output),
      PlacementTarget.output_index t = ok index ∧
      bald_output_apply_types.bald_layout_placement.PlacementTarget.output_section t =
        ok (some (~~~t)) ∧
      index.val = (~~~t).val ∧ s.outputs[index.val]? = some out := by
  cases stored with
  | drop h => contradiction
  | merge h => contradiction
  | whole id lt small sum =>
    have large : t > 2#u32 := by scalar_tac
    have inv : (~~~t).val = id.val := by
      change (~~~t.bv).toNat = _
      rw [BitVec.toNat_not]
      change 2^32 - 1 - t.val = _
      omega
    have found : PlacementTarget.output_section t = ok (some (~~~t)) := by
      unfold PlacementTarget.output_section
      simp only [PlacementTarget.MERGE,large,ite_true,lift,bind_ok,bald_layout_merge_types.OutputSectionId.from_u32]
    have yes : massert (core.option.Option.is_some (some (~~~t))) = ok () := Straight.holds _ rfl
    have cast : (UScalar.cast .Usize (~~~t) : Std.Usize).val = (~~~t).val := by
      rw [UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (by have := (~~~t).hBounds; scalar_tac)
    obtain ⟨r,run,exact_⟩ := bald_output_apply_types.output_exact t
    have hit : r = some (~~~t) := (exact_ _).mpr ⟨by omega,by rw [inv]; omega⟩
    refine ⟨_,_,?_,run.trans (congrArg ok hit),cast,List.getElem?_eq_getElem (by rw [cast,inv]; exact lt)⟩
    unfold PlacementTarget.output_index
    simp only [*,lift,bind_ok]

#print axioms read_exact
#print axioms indices
#print axioms get
#print axioms outside
#print axioms stable
#print axioms no_frame
#print axioms decode
end LinkReference.Equivalence.DriverScanTargets
