import DriverReadRanks

/-! The direct One/Object projection at bald-input/src/lib.rs:187,938.
Use the borrowed spelling and the rank supplied to the worker. Failure
outside the selected path is collapsed to absence. -/
open Aeneas Aeneas.Std Result LinkBytes bald_input_parse
namespace LinkReference.Equivalence.DriverReadRanks
open DriverProductionRoot (Raw)
open DriverReadJoin (input input_eq)
open DriverEagerOrigin
open DriverProductionCarry (materialize)
open bald_input_rank.bald_args_common (Input)
open DirectInputOrder (Index)

variable {σ τ ρ : Type} [Foreign σ] [bald_output_apply_types.Foreign τ]
  [bald_input_rank.Foreign ρ] [Calls σ] (c : Context σ τ)

/-- Pass arbitrary file metadata to expand_object. The recorder is empty
and the non-bitcode test uses exactly the bytes passed to object_file. -/
structure Time where
  cacheable : Bool
  racy : Bool
  mtime : Std.U64
  timeStamp : Std.U32

def invoke (nm : Str) (d : Slice Std.U8) (rank : Std.U32) (time : Time) :
    Option (BaldStage.Parsed τ) :=
  match (bald_input_storage.native_names.LinkStorage.has_native_name c.storage nm).match,
      (bald_input_cache_state.CacheRecorder.is_enabled (σ := σ) none).match,
      (bald_input_scan.is_bitcode d).match, c.storage.lld_input_validation.match with
  | .ok native, .ok enabled, .ok bit, .ok lld =>
    (ParseOrigin.expandObject (parsed c.par c.storage nm d lld) native rank.bv
      ⟨time.racy,nm,time.mtime,time.timeStamp⟩ time.cacheable enabled bit).map
        fun out => materialize c.views (updated out)
  | _, _, _, _ => none

def one {paths : List String} (disk : CoreLink.Files) (time : Index paths → Time)
    (i : Index paths) (arg : Input (σ := ρ)) (rank : Std.U32) :
    Option (Raw (BaldStage.Parsed τ)) := do
  let .File (.Borrowed nm) := arg.kind | none
  let b ← disk.read (paths.get i)
  if fits : b.size ≤ Std.Usize.max then
    return ⟨paths.get i,b,← invoke c nm (input b fits) rank (time i)⟩
  else none

theorem one_ok {paths : List String} {disk : CoreLink.Files} (time : Index paths → Time)
    (i : Index paths) (arg : Input (σ := ρ)) {rank b u}
    (kind : ∃ h, arg.kind = .File (.Borrowed (toStr (paths.get i) h)))
    (read : disk.read (paths.get i) = some b)
    (output : Written c rank (paths.get i) b u) :
    one c disk time i arg rank = some ⟨paths.get i,b,u⟩ := by
  obtain ⟨_,kind⟩ := kind
  obtain ⟨short,d,a,native,mid,tag,eq,bit,disabled,validation,_,_,_,query,_,_,_,expanded,
    _,_,_,file,_⟩ := output
  subst b
  have fits : (bytes d.val).size ≤ Std.Usize.max := by rw [bytes_size]; exact d.property
  simp only [one,kind,read,Option.bind_some,Option.bind_eq_bind,dite_eq_left fits,input_eq]
  simp only [invoke,query,disabled,bit,validation,Result.match.ok,expanded]
  rw [file]
  rfl

#print axioms one_ok
end LinkReference.Equivalence.DriverReadRanks
