import DriverMapSettledCaller
import DriverMapSettledSize
import DriverMapSettledFile
import DriverSettleExtract

/-!
Regeneration from the repository root, for each flag true and false
in separate absolute directories D, with the pinned Rust and Lean:

    PYTHONPATH=verification python3 - D FLAG <<'PY'
    import sys, driver_settle_extract as m
    d, f = m.Path(sys.argv[1]), sys.argv[2]
    m.run(d, f == "true")
    m.verify(d, (d / (f + ".mir")).read_text(), f == "true")
    PY

The second verification restores the clean MIR after the negative tests.
Compile DriverSettleExtract.lean with D on LEAN_PATH. Generate the caller
and MapReturn imports per DriverMapSettledCaller, DriverMapExtract and
DriverMapReturnWorker in one frontend invocation, with both dev overflow
checks and debug assertions set to FLAG. Include -p bald-output-section-headers.
Run scripts/check-crates-aeneas.py --format elf --clean-only --keep H
~/aeneas output-section-headers once. Add H/elf/modules and the matching
H/elf/{checked,unchecked}/output-section-headers/clean to the pinned Lake
LEAN_PATH along with D and the compiled DriverFreshZeros dependencies.
Compile all imports before dependents with lean -DwarningAsError=true.
-/
namespace DriverMapSettled
open DriverMapExtract DriverMapReturn DriverSettleExtract LinkRoutes

/-- Live inputs at block 62. symBytes and strBytes are the two sizes
chosen by write_inner. The arithmetic is exact under the budget below.
align_up_pow2(_,8) rounds to the next multiple, sym_size(X86_64)=24. -/
structure Source where
  names : bald_output_section_headers.SectionNames
  outputs : Aeneas.Std.Usize
  dataEnd : Nat
  symBytes : Nat
  strBytes : Nat
  sectionBytes : Nat

def Source.sym (s : Source) := (s.dataEnd + 7) / 8 * 8
def Source.last (s : Source) := s.sym + s.symBytes + s.strBytes

def Fits (s : Source) : Prop :=
  s.sectionBytes < 2^64 ∧
  s.last + 4 * (s.symBytes / 24) + s.names.bytes.val.length + 12 +
    64 * (s.outputs.val + 5) ≤ 65536

private def word (n : Nat) (h : n < 2^64) : Aeneas.Std.U64 :=
  Aeneas.Std.UScalar.ofNatCore n h

def tables (s : Source) (h : Fits s) : Tables :=
  let bound := h.2
  { names := s.names, outputs := s.outputs
    sym := word s.sym (by unfold Source.last at bound; omega)
    last := word s.last (by omega)
    symbols := word (s.symBytes / 24) (by omega) }

theorem regular (s : Source) (h : Fits s) : Regular (tables s h) := by
  change s.sym ≤ s.last ∧ _
  exact ⟨by unfold Source.last; omega, h.2⟩

/-- Observable file operations. The extension returns the on-disk bytes
of this handle, and mmap observes that same handle in its new state.
The replacement hook is completely arbitrary. -/
structure Ops (F : Type) where
  metadata : F → Except Unit Nat
  replace : Opened F Nat → Unit → Unit → Bool × Opened F Nat
  extend : F → Nat → Option ByteArray
  mmap : F → ByteArray → Option ByteArray

inductive Exit where
  | metadataError | lengthError | mapError (reason : Outcome) | ready (bytes : ByteArray)

variable {F : Type}

def settled (ops : Ops F) (file : F) (n : Nat) :=
  settle ops.metadata id false ops.replace file none false n () ()

/-- Only the normal leaf moves the writer map. A refused mapping must
reach the map_output residual, not a different error continuation. -/
def mappedExit (s : Source) (n : Nat) (os : Option ByteArray)
    (ok err : Caller.Path) : Option Exit := do
  let r : Request := ⟨n, s.sym, s.sectionBytes, none⟩
  match ← DriverMapReturn.project r os with
  | .ok _ _ =>
    guard (ok == .ready)
    let b ← os
    return .ready (← visible r b)
  | reason =>
    guard (err == .propagated .map)
    return .mapError reason

/-- Interpret the extracted attempt nodes with the returned tuple.
On metadata error the ordering is unused. No length or mapped capacity
is provided by the caller of this projection. -/
def run (s : Source) (h : Fits s) (ops : Ops F) (file : F) : Option Exit := do
  let .ok n := (fileSize (tables s h)).match | none
  let (_, result) ← settled ops file n.val
  let order := match result with
    | .error _ => Ordering.lt
    | .ok (_, _, len) => compare len n.val
  let .attempt .settle next refused ← Caller.project order | none
  match result with
  | .error _ => do
    guard (refused == .propagated .settle)
    return .metadataError
  | .ok (f, prepared, _) => do
    guard prepared.isNone
    let .attempt .extend next' failed := next | none
    match ops.extend f n.val with
    | none => do
      guard (failed == .propagated .extend)
      return .lengthError
    | some disk => do
      let .attempt .map ok err := next' | none
      mappedExit s n.val (ops.mmap f disk) ok err

theorem transfer (s : Source) (h : Fits s) (ops : Ops F) (file : F)
    (empty : ops.metadata file = .ok 0) :
    ∃ n, fileSize (tables s h) = .ok n ∧
      settled ops file n.val = some (false, .ok (file, none, 0)) ∧
      Small ⟨n.val, s.sym, s.sectionBytes, none⟩ ∧ s.sym ≤ n.val ∧
      run s h ops file =
        match ops.extend file n.val with
        | none => some .lengthError
        | some disk => mappedExit s n.val (ops.mmap file disk) .ready (.propagated .map) := by
  obtain ⟨n, size, pos, small, sym, _⟩ := smallSize _ (regular s h)
  have stayed : settled ops file n.val = some (false, .ok (file, none, 0)) :=
    ordinary_no_map empty
  change s.sym ≤ n.val at sym
  have ord : compare 0 n.val = Ordering.lt := Nat.compare_eq_lt.mpr pos
  refine ⟨n, size, stayed, ⟨⟨pos, by change n.val < 1048576; omega,
    by change s.sym < 2^64; omega, h.1, by simp⟩, rfl, small⟩, sym, ?_⟩
  unfold run
  simp [size, stayed, ord, Caller.fresh, guard]

theorem metadataFailure (s : Source) (h : Fits s) (ops : Ops F) (file : F)
    (failed : ops.metadata file = .error ()) :
    run s h ops file = some .metadataError := by
  obtain ⟨n, size, _⟩ := smallSize _ (regular s h)
  unfold run settled
  simp [size, metadata_error failed, Caller.fresh, guard]

#print axioms regular
#print axioms transfer
#print axioms metadataFailure
end DriverMapSettled
