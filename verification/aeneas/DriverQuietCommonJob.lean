import DriverQuietCommonFrame

/-! The boundary between resolution::run and closure #18. With no
script the numeric-assignment routine only mutates absolute_assigned.
The outer caller moves lazy_definitions and lazy_default_versions.
Expose all three columns, including the identity specialization.
These are the projected stores, not a verification of the intervening
callee bodies, argument materialization or arrival at bb491. -/
noncomputable section
namespace LinkReference.Equivalence.DriverQuietCommon
open Aeneas Aeneas.Std Result
open bald_undefined_diagnose DriverProductionRefusal DriverDiagnoseJoin DriverCommonBridge
open DriverPcCombine

variable {δ : Type} [bald_undefined_diagnose.Foreign δ]

structure Columns where
  absolute : alloc.vec.Vec bald_input_types.GlobalId
  lazyDefs : alloc.vec.Vec (Slice Std.U8)
  versions : alloc.vec.Vec (Slice Std.U8)

def store (r : BoundResolution δ) (c : Columns) : BoundResolution δ :=
  {r with
    absolute_assigned := c.absolute
    lazy_definitions := c.lazyDefs
    lazy_default_versions := c.versions}

def original (r : BoundResolution δ) : Columns :=
  ⟨r.absolute_assigned,r.lazy_definitions,r.lazy_default_versions⟩

theorem identity (r : BoundResolution δ) : store r (original r) = r := rfl

/-- Close the diagnostic loan with its returned value. There is no
independently chosen file_globals argument. Use the discard slice on
the same job, the observation used by DerefMut in the apply closure. -/
def start (F : Type) (q : Path δ) (j : Job δ) (c : Columns) (force : Bool) :=
  letI := q.installed
  match j.call.match with
  | .ok (.Ok (),r,back) => serial F (store (back r) c) j.args.discarded force
  | _ => none

variable {q : Path δ} {j : Job δ} {r : BoundResolution δ}

/-- Use the four fields which diagnosis and the closure share.
The remaining switches are the ones in PostApply.pair. -/
def captured (a : Job δ) : DriverPostApply.Captured :=
  {DriverPostApply.pair with
    gc_sections := a.args.gc_sections
    ld_lld := a.args.ld_lld
    relocatable := a.args.relocatable
    shared := a.args.shared}

theorem sameCapture (a : Job δ) (gnu : a.args.ld_lld = false)
    (gc : a.args.gc_sections = false) (exe : a.args.shared = false)
    (final : a.args.relocatable = false) (F : Type) :
    captured a = DriverPostApply.pair ∧
    DriverPostDispatch.toEdit F (captured a) a.res a.args.discarded =
      some (entry,[],a.res,a.args.discarded) := by
  obtain ⟨_,off,icf,kind,mode,_⟩ := DriverPostApply.pair_flags
  constructor
  · unfold captured DriverPostApply.pair
    rw [gc,gnu,exe,final,off,kind,mode]
    rfl
  · exact DriverPostDispatch.quiet F _ _ _ rfl rfl rfl icf

theorem diagnosed (h : Outcome q j r)
    (gnu : j.args.ld_lld = false) (gc : j.args.gc_sections = false)
    (F : Type) (c : Columns) (force : Bool) :
    let a := actual j r
    let out := store r c
    Uses a r ∧ out.has_common = pcCommon ∧ out.has_common = false ∧
    out.file_globals = j.res.file_globals ∧
    Reaches F r a.args.discarded force ∧ Reaches F out a.args.discarded force ∧
    start F q a c force = some (entry,DriverPostEdit.negatives,[],out,j.args.discarded) := by
  have fromJob : Uses (actual j r) r := uses h gnu gc r
  have bit := fromJob.1.trans pc_inputs.2
  have ids : r.file_globals = j.res.file_globals := by rw [h.edits.rest]
  have moved := forward F (store r c) j.args.discarded force bit
  refine ⟨fromJob,fromJob.1,bit,ids,forward F r _ force bit,moved,?_⟩
  let _ : Calls δ := q.installed
  dsimp only [start]
  rw [h.success.call]
  exact moved.2.2

#print axioms identity
#print axioms sameCapture
#print axioms diagnosed
end LinkReference.Equivalence.DriverQuietCommon
