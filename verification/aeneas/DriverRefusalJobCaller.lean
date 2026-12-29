import DriverDiagnoseJoin
import DriverRefusalTables

/-! At resolution::run, keep the actual operands of the serial call.
The initial Resolution comes from the binder. Only the resolution returned
by the subsequent mutable calls can be borrowed at bb488. -/
namespace LinkReference.Equivalence.DriverRefusalJob
open Aeneas Aeneas.Std Result bald_undefined_diagnose
open DriverProductionRefusal DriverDiagnoseJoin DriverResolutionState
open Control_bald_elf_finish_resolution
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

abbrev Res (σ : Type) [Foreign σ] := bald_undefined_diagnose.bald_resolve_types.Resolution (σ := σ)

/-- The worker and GNU static switches are those of ordinary_route.
The following sites include the shared=false arm, the precise constructor
order, and the two-phase borrow of _264. -/
def Operands : Prop :=
    instructions fn_run.toList 483 = [.assign "_645" "copy _18.enabled",
      .assign "_646" "copy _9.pic",
      .assign "_647" "copy _9.relocatable",
      .assign "_648" "copy _73",
      .assign "_649" "&(*_21) with_metadata(read _21.metadata)",
      .assign "_653" "&_30",
      .assign "_652" "&(*_653)",
      .call "_651" "alloc::vec::{impl core::ops::deref::Deref<[T]> for alloc::vec::Vec<T>}::deref<'10622, core::option::Option<alloc::vec::Vec<bool>>, alloc::alloc::Global>(move _652)"] ∧
    instructions fn_run.toList 484 = [.assign "_650" "&(*_651) with_metadata(read _651.metadata)",
      .assign "_654" "copy _9.unresolved",
      .assign "_655" "copy _9.undef_action",
      .assign "_656" "&(*_12) with_metadata(read _12.metadata)",
      .assign "_659" "&(*_13)",
      .call "_658" "bald_dso_selection_policy::required::{bald_dso_selection_policy::required::RequiredSymbols<'a>}::early<'10628, '10632>(move _659)"] ∧
    instructions fn_run.toList 485 = [.assign "_657" "&(*_658) with_metadata(read _658.metadata)",
      .assign "_661" "copy _9.shared"] ∧
    instructions fn_run.toList 487 = [.assign "_660" "const false"] ∧
    instructions fn_run.toList 488 = [.assign "_663" "copy _9.no_undefined",
      .assign "_664" "copy _9.symbols.ld_lld",
      .assign "_665" "copy _19.strip_debug",
      .assign "_644" "bald_undefined_diagnose::UndefinedDiagnosticInputs { gc_sections: move _645, pic: move _646, relocatable: move _647, script: move _648, discarded: move _650, files: move _649, unresolved: move _654, undef_action: move _655, ignore_unresolved: move _656, require_defined: move _657, shared: move _660, no_undefined: move _663, ld_lld: move _664, debug: move _665 }",
      .assign "_667" "&(*_1)",
      .assign "_668" "&(*_3)",
      .assign "_670" "&mut _264",
      .assign "_669" "&two-phase-mut (*_670)",
      .assign "_671" "copy _644",
      .call "_666" "bald_undefined_diagnose::diagnose_live_undefined<'10662, '10663, '10664, '10665, '10666>(move _667, move _668, move _669, move _671)"]

theorem operands : Operands := diagnosis.2.2.2.2.2.2

/-- The values projected from _3, _18, _9, _73, _30, _21, _12 and
_19. The Path also retains the policy world used at _13. -/
structure Caller (σ : Type) [Foreign σ] where
  path : Path σ
  diagnostics : bald_args_diagnostics.Diagnostics (σ := σ)
  enabled : Bool
  pic : Bool
  relocatable : Bool
  script : Option (bald_script_sections.Sections (σ := σ))
  discarded : alloc.vec.Vec (Option (alloc.vec.Vec Bool))
  files : Slice (bald_input_types.ObjectFile (σ := σ))
  unresolved : bald_args_elf.Unresolved
  action : bald_args_elf.UndefAction
  ignored : Slice String
  shared : Bool
  noUndefined : Bool
  lld : Bool
  debug : bald_layout_bin_names.DebugOutput

variable {σ : Type} [Foreign σ] (c : Caller σ)

def Caller.inputs (gc : Bool) (names : Slice String) : UndefinedDiagnosticInputs (σ := σ) :=
  { gc_sections := gc, pic := c.pic, relocatable := c.relocatable
    script := c.script, discarded := c.discarded.deref, files := c.files
    unresolved := c.unresolved, undef_action := c.action
    ignore_unresolved := c.ignored, require_defined := names
    shared := c.shared && !c.relocatable, no_undefined := c.noUndefined
    ld_lld := c.lld, debug := c.debug }

def Caller.job (r : Res σ) : Job σ :=
  ⟨c.diagnostics,r,c.inputs c.enabled (Slice.new String)⟩

/-- Only the intermediate arguments carry a placeholder for required
names. arrive installs the translated early result before diagnosis. -/
def Caller.measure (gc : Bool) (bound : Res σ) : Option (Job σ) :=
  arrive c.path ⟨c.diagnostics,bound,c.inputs gc (Slice.new String)⟩

/-- Local pre-call contracts. Includes the actual alias and restoration
footprints. No all-defined test, readiness or diagnostic result. -/
structure Before (bound aliased restored : Res σ) : Prop where
  earlier : Earlier c.path (c.job bound) aliased restored
  static_ : c.shared = false
  fixed : c.pic = false
  final : c.relocatable = false
  off : c.enabled = false

variable {c} {bound aliased restored : Res σ}

theorem measured (h : Before c bound aliased restored) :
    Operands ∧
    path c.path.allocate c.path.print = some (pcs c.path.allocate c.path.print) ∧
    names c.path = ok (Slice.new String) ∧
    fromBinder c.path.allocate c.path.print c.path.finish c.path.sites
      (c.job restored).args bound = some restored ∧
    Writes OrdinaryWrite bound restored ∧
    c.measure c.enabled bound = some (c.job restored) := by
  let j := c.job bound
  let q := c.path
  have early : names q = ok (Slice.new String) :=
    (@DriverQuietRequired.early (DriverQuietRequired.Policy σ) _ q.policy q.elf q.dsos h.earlier.empty).2
  have exe : j.args.shared = false := by simp [j,Caller.job,Caller.inputs,h.static_]
  have old := h.earlier
  obtain ⟨arrived,edits,_⟩ := afterFinish q.allocate q.print q.sites (arguments j)
    bound aliased restored old.noCommon old.aliasCall old.aliases old.common old.referenceCall
    old.references old.dynamic old.lto old.gnu exe old.script h.off
  have state : fromBinder q.allocate q.print q.finish q.sites (arguments j) bound = some restored :=
    Option.bind_eq_some_iff.mpr
      ⟨bound,finishResult q.finish bound old.bounds old.provides old.install,arrived⟩
  refine ⟨operands,DriverResolutionState.reached _ _,early,state,edits,?_⟩
  change arrive q j = _
  rw [arrive,early]
  change (fromBinder q.allocate q.print q.finish q.sites (arguments j) bound).bind
    (fun r => some (actual j r)) = _
  rw [state]
  rfl

#print axioms operands
#print axioms measured
end LinkReference.Equivalence.DriverRefusalJob
