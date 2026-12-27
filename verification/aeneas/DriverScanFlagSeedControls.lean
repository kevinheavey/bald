import DriverScanFlagSeedLive
import ScanHeardWitness
import FlagWitness

/-! The two outputs have the same length, low bits and reduction after
a swap. The control must reject that swap on position alone. -/
open Aeneas Aeneas.Std Result bald_reloc
namespace LinkReference.Equivalence.DriverScanFlagSeed.Controls
open DriverProductionFlags DriverGlobalFlagsExtract DriverScanSeeds
open GlobalFlags.Example (World rest wanted)
open ScanHeardWitness (Toy some_ resolved populated)
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private def file : bald_input_types.ObjectFile (σ := World) := by
  constructor
  case data => exact ScanHeardWitness.code
  case e_machine => exact 62#u16
  case first_global => exact 1#usize
  case symbols => exact some_ [⟨0#u32,0#u8,0#u8,0#u16,0#u64,0#u64⟩,
    ⟨1#u32,22#u8,0#u8,0#u16,0#u64,0#u64⟩,⟨3#u32,16#u8,0#u8,0#u16,0#u64,0#u64⟩]
  all_goals nothing

private def first := {wanted with «def» := bald_resolve_types.Definition.DeferredUndef}
private def common := bald_resolve_types.Definition.Common 4#u64 4#u64
private def second (d : bald_resolve_types.Definition) := {wanted with «def» := d}

private def walk (d : bald_resolve_types.Definition) : Walk World where
  files := some_ [file]
  r := {rest with
    globals := alloc.vec.Vec.from [first,second d] (by simp; scalar_tac)
    file_globals := alloc.vec.Vec.from [populated.globals] (by simp; scalar_tac)}
  weak := none
  ahead := true
  dead := fun _ => false

private def binding (d : bald_resolve_types.Definition) : BaldStage.Binding Toy :=
  ⟨[resolved .DeferredUndef,resolved (definition d)],[populated.globals.val],fun _ _ => false⟩

private def input (d : bald_resolve_types.Definition) : Inputs Toy where
  common := {populated.common with
    resolution := {populated.common.resolution with
      globals := alloc.vec.Vec.from (binding d).globals (by simp [binding]; scalar_tac)
      file_globals := alloc.vec.Vec.from [populated.globals] (by simp; scalar_tac)}
    global_flags := some_ [1#u8]}
  options := {ScanHeardWitness.options with files := some_ [{populated.obj with e_machine := 62#u16}]}
  places := 0#u32
  obj := {populated.obj with e_machine := 62#u16}
  file := 0#u32
  globals := populated.globals
  hasIfunc := fun _ => false
  emitSymtab := true
  pie := true

private theorem same (d) : Same (walk d) (binding d) (input d) := by
  constructor <;> rfl

private theorem fits (d) : Fits (walk d).r.globals.val.length := by
  change Fits 2
  exact ⟨by decide,by scalar_tac⟩

private theorem facts : JobFacts (walk common) (binding common) (input common) := by
  refine ⟨same _,fits _,?_,rfl,?_,rfl,rfl,rfl⟩
  · simp [NoDSO,binding,resolved,regular,definition,common]
  · intro _ _; rfl

private def vec (a b : Std.U8) := alloc.vec.Vec.from [a,b] (by simp; scalar_tac)

private theorem compute (d : bald_resolve_types.Definition) :
    (walk d).run (walk d).call =
      (do
        let f ← global_flags_of ((walk d).call.policy (walk d).files (walk d).r)
          (1#u32,second d) false
        ok [0#u8,f]) := by
  obtain ⟨l0,i,i0,h0⟩ := (slot (fits d) (n := 0) (by change 0 < 2; decide)).2
  obtain ⟨l1,j,i1,h1⟩ := (slot (fits d) (n := 1) (by change 1 < 2; decide)).2
  have a : i = 0#u32 := by scalar_tac
  have b : j = 1#u32 := by scalar_tac
  subst i j
  rw [result]
  change collect _ 0 [first,second d] = _
  have zero (p : FlagPolicy (σ := World)) : global_flags_of p (0#u32,first) false = ok 0#u8 := by
    simp [first,global_flags_of,definition_flags]
  simp only [collect,Nat.reduceAdd,l0,l1,_root_.dite_true,i0,i1,lookup,bind_ok,zero,Std.bind_assoc]

private theorem ran : (walk common).vector = ok (vec 0#u8 6#u8) := by
  rw [vector_ok,compute]
  simp [vec,second,common,global_flags_of,definition_flags,GlobalFlags.base,GlobalFlags.relaxable]
  decide

theorem successful :
    let q := job (walk common) (vec 0#u8 6#u8) (input common)
    (context q).common.global_flags.val = [0#u8,6#u8] ∧
    ∃ x, start q = ok x ∧ Ready q x ∧ seed x = ok fresh := by
  obtain ⟨_,_,x,hx,h,seeded,_⟩ := live facts ran
  exact ⟨by rfl,x,hx,h,seeded⟩

theorem reordered :
    ¬ Reached (walk common).files (walk common).r (binding common)
      (job (walk common) (vec 6#u8 0#u8) (input common)) := by
  rw [reached_iff (same _) (fits _)|>.2,ran,ok.injEq]
  intro eq
  have head := congrArg (fun v : alloc.vec.Vec Std.U8 => v.val.head?) eq
  change some 0#u8 = some 6#u8 at head
  revert head
  decide

private def library := bald_resolve_types.Definition.Dynamic 1#u32 0#u8 0#u64 false

theorem interposing :
    let q := job (walk library) (vec 0#u8 9#u8) (input library)
    (walk library).vector = ok (vec 0#u8 9#u8) ∧
      (options q).has_interposable = true ∧ ¬ DriverScanSeeds.Static q := by
  have h : (walk library).vector = ok (vec 0#u8 9#u8) := by
    rw [vector_ok,compute]
    simp [vec,second,library,global_flags_of,definition_flags,GlobalFlags.dynamic,GlobalFlags.interposable]
    decide
  have blocked : ¬ NoDSO (binding library) := by
    simp [NoDSO,binding,resolved,regular,definition,library]
  have bits := local_iff (same _) (fits _) h
  exact ⟨h,Bool.eq_true_of_not_eq_false (fun bad => blocked (bits.2.2.2.mp bad)),
    fun st => blocked (bits.2.1.mp st.localOnly)⟩

/-- The template contains the stale byte 1. This successful walk replaces
it, reaches both warnings paths, and retains the second ID at index 1. -/
theorem first_job :
    let s := walk common
    let p := input common
    let v := vec 0#u8 6#u8
    DriverScanFlagSeed.first s p = ok (job s v p) ∧
    (∀ d n m, viaWarnings s p (fun _ => v.slice) d n m =
      some (false,[false,false,false,p.options.no_reloc_overflow,absolute (job s v p)],false)) ∧
    ∃ id : bald_input_types.GlobalId, id.val = 1 ∧
      global_flags_of (s.call.policy s.files s.r) (id,second common) false = ok 6#u8 := by
  refine ⟨?_,fun d n m => (liveWithWarnings facts ran d n m).2.1,?_⟩
  · simp only [DriverScanFlagSeed.first,ran,bind_ok]
  · obtain ⟨_,id,f,eq,byte,pos⟩ := slot_byte _ (fits _) ran 1 (second common) rfl
    have hf : 6#u8 = f := Option.some.inj pos
    exact ⟨id,eq,byte.trans (congrArg ok hf.symm)⟩

#print axioms first_job
#print axioms successful
#print axioms reordered
#print axioms interposing

/-- The second definition points past the one-file input. Do not
silently scan the first byte or reuse the stale input table. -/
private def missing := bald_resolve_types.Definition.Section ⟨1#u32,0#u32⟩

theorem fails_second : (walk missing).vector = fail .arrayOutOfBounds := by
  apply failed
  rw [compute]
  have atId : bald_input_types.GlobalId.index 1#u32 = ok 1#usize := by
    simp [bald_input_types.GlobalId.index]
    scalar_tac
  have notSwept : swept (walk missing).r 1#usize = ok false := by
    obtain ⟨q,small,_⟩ := UScalar.div_spec 1#usize (y := 64#usize) (by simp)
    have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U64)
        (walk missing).r.gc_dead_globals.deref q = ok none := by
      change ok ([] : List Std.U64)[q.val]? = _
      simp
    simp only [swept,small,bind_ok,get]
  have fileId : bald_input_types.FileId.index 1#u32 = ok 1#usize := by
    simp [bald_input_types.FileId.index]
    scalar_tac
  have symId : bald_input_types.SymbolId.index 0#u32 = ok 0#usize := by
    simp [bald_input_types.SymbolId.index]
    scalar_tac
  have past : Slice.index_usize (walk missing).files 1#usize = fail .arrayOutOfBounds := rfl
  unfold missing at notSwept past
  simp only [global_flags_of,definition_flags,second,missing,uncurry,section_flags,
    Bool.false_eq_true,ite_false,atId,notSwept,fileId,symId,bind_ok,
    DriverScanPrepareExtract.Call.policy,past,bind_fail]

theorem no_partial_job :
    DriverScanFlagSeed.first (walk missing) (input missing) = fail .arrayOutOfBounds := by
  simp [DriverScanFlagSeed.first,fails_second]

#print axioms no_partial_job
#print axioms fails_second
end LinkReference.Equivalence.DriverScanFlagSeed.Controls
