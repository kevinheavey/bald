import DriverPositiveDiagCandidates
import DriverDiagnosticRoom

/-! Positive live-undefined diagnosis for static GNU executables. -/
open Aeneas Aeneas.Std Result
namespace bald_undefined_diagnose.DriverPositiveDiag
open bald_undefined_collect.candidates
open bald_resolve_types (Resolution)
open bald_args_elf (Unresolved)
variable {σ : Type} [Foreign σ] [Calls σ]

/-- Only the explicit indices require bounds. The tail range stops at the
slice length, including when its starting point is already past the end. -/
def ready (res : Resolution (σ := σ)) : Bool :=
  res.globals.val.all quiet &&
    res.undefined.val.all fun id => decide ((show Std.U32 from id).val < res.globals.val.length)

/-- The one foreign contract used here. The Rust routine returns immediately
for an empty list of required names, before consulting any provider. -/
def EmptyRequired (σ : Type) [Foreign σ] [Calls σ] : Prop :=
  ∀ (names : Slice String) (res : Resolution (σ := σ)) diagnostics, names.val = [] →
    bald_dso_selection_policy.required.check
      diagnose_live_undefined.closure.Insts.CoreOpsFunctionFnMutTupleShared4SliceU8Bool
      names res false () diagnostics = ok (.Ok ())

private theorem policy (u : Unresolved) :
    ∃ b, core.slice.Slice.contains Unresolved.Insts.CoreCmpPartialEqUnresolved
      (Array.to_slice (Array.make 2#usize [Unresolved.ReportAll,Unresolved.IgnoreInSharedLibs])) u = ok b := by
  cases u <;> simp [core.slice.Slice.contains,Array.to_slice,Array.make,List.anyM,
    Unresolved.Insts.CoreCmpPartialEqUnresolved.eq,Discriminant.read_discriminant,Unresolved.read_discriminant] <;>
      first | exact .inl rfl | exact .inr rfl | exact .inr (bind_ok false (fun _ => ok true))

/-- The actual serial caller finishes, returns Rust success and leaves the
resolution unchanged. No file, section or relocation access is needed.
In particular the file-global rows and the live masks may be arbitrary. -/
theorem serial (required : EmptyRequired σ) (diagnostics)
    (res : Resolution (σ := σ)) (inputs : UndefinedDiagnosticInputs (σ := σ))
    (gnu : inputs.ld_lld = false) (fixed : inputs.pic = false) (exe : inputs.shared = false)
    (empty : inputs.require_defined.val = []) (tables : ready res = true) :
    diagnose_live_undefined .alone diagnostics res inputs =
      ok (.Ok (),res,fun later => { res with file_globals := later.file_globals }) := by
  obtain ⟨all,valid⟩ := Bool.and_eq_true_iff.mp tables
  have picked := noCandidates (globals := res.globals.deref) (ids := res.undefined.deref)
    (markers := res.start_stop_defined.deref) (rules := ⟨inputs.relocatable,false,false,false⟩)
    rfl rfl (fun g mem => (quiet_iff g).mp (List.all_eq_true.mp all g (by simpa [alloc.vec.Vec.deref] using mem)))
    (fun id mem => by simpa [alloc.vec.Vec.deref] using of_decide_eq_true (List.all_eq_true.mp valid id
      (by simpa [alloc.vec.Vec.deref] using mem))) res.undefined_tail
  obtain ⟨b,contains⟩ := policy inputs.unresolved
  have checked := required _ res diagnostics empty
  have nil_ (α : Type) : alloc.vec.Vec.is_empty (alloc.vec.Vec.new α) = ok true := by
    simp [alloc.vec.Vec.is_empty]
  simp only [diagnose_live_undefined,lift,bind_ok,contains,gnu,fixed,exe,Bool.false_eq_true,
    ite_false,picked,checked,diagnose_undefined,nil_,ite_true]
  simp [nil_]

/-- An ordinary file-backed link can supply the test from live-use facts.
For a WeakUndef with a strong reference, require a surviving relocation.
This excludes forced-only and dead-only references to such globals.
No retained use refers to an unresolved strong candidate. -/
theorem serialOfUses (required : EmptyRequired σ) (diagnostics)
    (res : Resolution (σ := σ)) (inputs : UndefinedDiagnosticInputs (σ := σ))
    (gnu : inputs.ld_lld = false) (fixed : inputs.pic = false) (exe : inputs.shared = false)
    (empty : inputs.require_defined.val = [])
    (valid : ∀ id ∈ res.undefined.val, (show Std.U32 from id).val < res.globals.val.length)
    (live : ∀ i g, res.globals.val[i]? = some g → g.def = .WeakUndef → g.strong ≠ 0#u32 →
      ∃ id, (show Std.U32 from id).val = i ∧
        Nonempty (Used res.globals.deref res.file_globals.deref inputs id))
    (settled : ∀ id g, res.globals.val[(show Std.U32 from id).val]? = some g →
      Used res.globals.deref res.file_globals.deref inputs id →
      g.strong ≠ 0#u32 → g.def = .WeakUndef → g.rank ≠ 0#u8) :
    diagnose_live_undefined .alone diagnostics res inputs =
      ok (.Ok (),res,fun later => { res with file_globals := later.file_globals }) := by
  apply serial required diagnostics res inputs gnu fixed exe empty
  refine Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr ?_,
    List.all_eq_true.mpr fun id h => decide_eq_true (valid id h)⟩
  intro g mem
  apply (quiet_iff g).mpr
  intro rank weak
  by_contra strong
  obtain ⟨i,atIndex⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨id,rfl,⟨use⟩⟩ := live i g atIndex weak strong
  exact settled id g atIndex use strong weak rank

/-- Under the checked rank-prefix invariant the global test also follows
from an empty candidate result. Skipping a still-undefined index by moving
the tail past it cannot be used as evidence for this direction. -/
theorem exactTest (res : Resolution (σ := σ))
    (few : res.globals.val.length < 2^32) (covered : DriverDiagnosticRoom.checkedPrefix res = true)
    (valid : ∀ id ∈ res.undefined.val, (show Std.U32 from id).val < res.globals.val.length) :
    ready res = true ↔
      undefined_candidates res.globals.deref (res.undefined.deref,res.undefined_tail)
        res.start_stop_defined.deref ⟨false,false,false,false⟩ = ok (alloc.vec.Vec.new _) := by
  constructor
  · intro test
    refine noCandidates rfl rfl ?_ ?_ _
    · intro g mem
      exact (quiet_iff g).mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp test).1 g
        (by simpa [alloc.vec.Vec.deref] using mem))
    · simpa [alloc.vec.Vec.deref] using valid
  intro ran
  have picked := candidates_exact (by simpa [alloc.vec.Vec.deref] using few) rfl ran
  refine Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr ?_,
    List.all_eq_true.mpr fun id h => decide_eq_true (valid id h)⟩
  intro g mem
  apply (quiet_iff g).mpr
  intro rank weak
  by_contra strong
  obtain ⟨i,atIndex⟩ := List.mem_iff_getElem?.mp mem
  have inside := (List.getElem?_eq_some_iff.mp atIndex).1
  let id : Std.U32 := UScalar.ofNatCore i (by change i < 2^32; omega)
  have place : i ∈ res.undefined.deref.val.map (fun x => (show Std.U32 from x).val) ++
      List.range' res.undefined_tail.val (res.globals.deref.val.length - res.undefined_tail.val) := by
    apply List.mem_append.mpr
    rcases DriverDiagnosticRoom.listed covered (id := id) atIndex rank with h | h
    · exact .inl (List.mem_map.mpr ⟨id,by simpa [alloc.vec.Vec.deref] using h,rfl⟩)
    · change res.undefined_tail.val ≤ i at h
      have lt : i < res.globals.deref.val.length := by simpa [alloc.vec.Vec.deref] using inside
      exact .inr (List.mem_range'_1.mpr ⟨h,by omega⟩)
  obtain ⟨c,here,_⟩ := strong_found picked place (g := g)
    (by simpa [alloc.vec.Vec.deref] using atIndex) rank weak strong (fun _ => rfl)
  simp at here

#print axioms serialOfUses
#print axioms exactTest
#print axioms serial
end bald_undefined_diagnose.DriverPositiveDiag
