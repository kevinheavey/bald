import DriverProductionFlagsScan
import FlagWitness
import ScanHeardWitness

/-! The last slot does not occur in the object's global map. Replacing
it by a DSO definition must still change the scan-wide reduction. -/
open Aeneas Aeneas.Std Result bald_reloc
namespace LinkReference.Equivalence.DriverProductionFlags.Controls
open GlobalFlags.Example (World rest wanted)
open ScanHeardWitness (Toy some_ resolved populated)
open DriverScanSeeds

private def rows (d : bald_resolve_types.Definition) : List bald_resolve_types.Global :=
  [{wanted with «def» := .Common 4#u64 4#u64},wanted,
   {wanted with «def» := .DeferredUndef},{wanted with «def» := d}]

private def source (d : bald_resolve_types.Definition) : bald_resolve_types.Resolution (σ := World) :=
  {rest with globals := alloc.vec.Vec.from (rows d) (by simp [rows]; scalar_tac)}

private def binding (d : bald_resolve_types.Definition) : BaldStage.Binding Toy :=
  ⟨(rows d).map (fun g => resolved (definition g.def)),[populated.globals.val],fun _ _ => false⟩

private def input (d : bald_resolve_types.Definition) (last : Std.U8) : Inputs Toy where
  common := {populated.common with
    preemptible := .Sparse ⟨[]⟩
    resolution := {populated.common.resolution with
      globals := alloc.vec.Vec.from (binding d).globals (by simp [binding,rows]; scalar_tac)}
    global_flags := some_ [6#u8,32#u8,0#u8,last] (by simp)}
  options := {ScanHeardWitness.options with files := some_ [populated.obj]}
  places := 0#u32
  obj := populated.obj
  file := 0#u32
  globals := populated.globals
  hasIfunc := fun _ => false
  emitSymtab := true
  pie := false

private theorem small (n : Nat) (h : n < 4) :
    ∃ (lt : n < 2^UScalarTy.Usize.numBits), ∃ id,
      bald_input_types.GlobalId.from_usize_unchecked (Std.Usize.ofNatCore n lt) = ok id := by
  have lt : n < 2^UScalarTy.Usize.numBits := by scalar_tac
  have fits : Std.Usize.ofNatCore n lt ≤ (UScalar.cast .Usize core.num.U32.MAX : Std.Usize) := by
    rw [UScalar.le_equiv,Std.Usize.ofNatCore,UScalar.ofNatCore_val_eq]
    simp [U32.rMax]
    omega
  refine ⟨lt,UScalar.cast .U32 (Std.Usize.ofNatCore n lt),?_⟩
  have check := Straight.holds _ fits
  clear fits
  simp only [bald_input_types.GlobalId.from_usize_unchecked,lift,bind_ok, *]

private theorem reached (d : bald_resolve_types.Definition) (last : Std.U8)
    (call : ∀ (p : FlagPolicy (σ := World)) id,
      global_flags_of p (id,{wanted with «def» := d}) false = ok last) :
    Reached (Slice.new _) (source d) (binding d) (input d last) := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,?_⟩
  obtain ⟨l0,_,i0⟩ := small 0 (by decide)
  obtain ⟨l1,_,i1⟩ := small 1 (by decide)
  obtain ⟨l2,_,i2⟩ := small 2 (by decide)
  obtain ⟨l3,_,i3⟩ := small 3 (by decide)
  let p := policy (Slice.new _) (source d) (input d last).options.publish_weak
  change collect p 0 (rows d) = ok [6#u8,32#u8,0#u8,last]
  have common (id) : global_flags_of p (id,{wanted with «def» := .Common 4#u64 4#u64}) false =
      ok 6#u8 := by simp [global_flags_of,definition_flags,GlobalFlags.base,GlobalFlags.relaxable]; decide
  have weak (id) : global_flags_of p (id,wanted) false = ok 32#u8 := by
    simp [global_flags_of,definition_flags,wanted,undefined_weak_flags,p,policy,GlobalFlags.weak,
      bald_resolve_types.LostCopy.Insts.CoreCmpPartialEqLostCopy.eq,Discriminant.read_discriminant,
      bald_resolve_types.LostCopy.read_discriminant,lift]
  have deferred (id) : global_flags_of p (id,{wanted with «def» := .DeferredUndef}) false =
      ok 0#u8 := by simp [global_flags_of,definition_flags]
  simp only [rows,collect,Nat.reduceAdd,l0,l1,l2,l3, _root_.dite_true,i0,i1,i2,i3,lookup,bind_ok,
    common,weak,deferred,call]

theorem discarded :
    DriverScanSeeds.Static (input (.DiscardedCommon 4#u64) 0#u8) := by
  have h := reached (.DiscardedCommon 4#u64) 0#u8
    (by intros; simp [global_flags_of,definition_flags])
  apply h.static _ rfl _ rfl rfl
  · simp [binding,rows,resolved,definition,regular,wanted]
  · simp [input]

theorem dynamic :
    let d := bald_resolve_types.Definition.Dynamic 1#u32 0#u8 0#u64 false
    Reached (Slice.new _) (source d) (binding d) (input d 9#u8) ∧
      (options (input d 9#u8)).has_interposable = true ∧ ¬ DriverScanSeeds.Static (input d 9#u8) := by
  intro d
  have h := reached d 9#u8 (by
    intros
    simp [d,global_flags_of,definition_flags,GlobalFlags.dynamic,GlobalFlags.interposable]
    decide)
  refine ⟨h,rfl,fun s => ?_⟩
  have all := h.exactly.2.mp s.localOnly
  simp [d,binding,rows,resolved,definition,regular,wanted] at all

/-- Preemption alone suffices, even for the ordinary COMMON in slot zero. -/
theorem preempted (p : FlagPolicy (σ := World)) :
    global_flags_of p (0#u32,{wanted with «def» := .Common 4#u64 4#u64}) true = ok 5#u8 := by
  simp [global_flags_of,definition_flags,GlobalFlags.interposable,GlobalFlags.base]
  decide

#print axioms preempted
#print axioms discarded
#print axioms dynamic
end LinkReference.Equivalence.DriverProductionFlags.Controls
