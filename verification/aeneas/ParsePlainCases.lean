import ParsePlain
import ObjectWitness

/-! Exercise the plain domain on a GNU as object with a call relocation.
Each negative control changes the file, then reads the resulting bytes. -/
open Aeneas Aeneas.Std Result LinkBytes
open Relr.Elf.Objects (readInfoAs FileInfo)
open LinkReference.Equivalence (Malformed)
namespace bald_input_parse.Sample
set_option maxRecDepth 16384

theorem sample_plain : plainSections (bytes sample) sampleInfo = true := by
  rw [sample_file]
  decide +kernel

/-- Bald accepts the object in the world of `ObjectModel`. -/
theorem plain_accepted (wide : System.Platform.numBits = 64) (different : Different) (par) :
    ∃ (d : Slice Std.U8) (o : _), d.val = sample ∧ object_file (σ := World) par storage (toStr "t.o") d
      { lld := false, cache := none, lto := .Probe, cache_key := none, prehashed_globals := none } = ok (.Ok o) := by
  have := quiet different
  have := quiet_tables
  have := quiet_classes
  have size : sample.length = 744 := by decide +kernel
  have max : 2^32 ≤ Std.Usize.max := by simp [Std.Usize.max,Std.Usize.numBits,wide]
  have val : (Slice.from sample (by omega)).val = sample := Slice.from_val _ _
  have complete := plain_complete (σ := World) wide layouts relas ids (blames wide different)
    (par := par) (storage := storage) (nm := toStr "t.o") (d := .from sample (by omega))
    (options := { lld := false, cache := none, lto := .Probe, cache_key := none, prehashed_globals := none })
    rfl gnu rfl (by
      rw [val,sample_info]
      intro f eq
      cases eq
      exact sample_plain)
  obtain ⟨o,run⟩ := complete.resolve_right (by
    rw [val]
    exact fun bad => sample_sound (bad _ sample_info))
  exact ⟨_,o,val,run⟩

private def reads (b : ByteArray) (f : FileInfo) : Bool :=
  match readInfoAs 8 1 b with
  | .ok g => decide (g = f)
  | .error _ => false

private theorem reads_ok {b f} (h : reads b f = true) : readInfoAs 8 1 b = .ok f := by
  unfold reads at h
  split at h
  · rename_i run
    rw [run,of_decide_eq_true h]
  · cases h

/-- ELF64 ET_REL with only the null section and its section-name table.
Vary sh_name, the high byte of sh_flags, and the spelling in that table. -/
private def tiny (off high second : UInt8) (stab := false) : ByteArray :=
  let (a,b,c,d,e,f) : UInt8 × UInt8 × UInt8 × UInt8 × UInt8 × UInt8 :=
    if stab then (116,97,98,115,116,114) else (100,101,98,117,103,95)
  ⟨#[
  127,69,76,70,2,1,1,0,0,0,0,0,0,0,0,0,1,0,62,0,1,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,64,0,0,0,0,0,0,0,0,0,0,0,64,0,0,0,0,0,64,0,2,0,1,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  off,0,0,0,3,0,0,0,0,high,0,0,0,0,0,0,0,0,0,0,0,0,0,0,192,0,0,0,0,0,0,0,
  10,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,46,second,a,b,c,d,e,f,0]⟩

private def info (flags : Nat) : FileInfo :=
  ⟨#[⟨0,0,0,0,0,0,0,0⟩,⟨1,3,flags,192,10,0,0,0⟩],0,#[]⟩

/-- Change only the compression flag or only the x in .xdebug_. -/
theorem marker_controls :
    readInfoAs 8 1 (tiny 1 0 120) = .ok (info 0) ∧ plainSections (tiny 1 0 120) (info 0) = true ∧
    readInfoAs 8 1 (tiny 1 8 120) = .ok (info 2048) ∧ plainSections (tiny 1 8 120) (info 2048) = false ∧
    readInfoAs 8 1 (tiny 1 0 122) = .ok (info 0) ∧ plainSections (tiny 1 0 122) (info 0) = false := by
  exact ⟨reads_ok (by decide +kernel),by decide +kernel,reads_ok (by decide +kernel),
    by decide +kernel,reads_ok (by decide +kernel),by decide +kernel⟩

/-- A .stabstr table requests rewriting without either compression marker. -/
theorem stabs_control : readInfoAs 8 1 (tiny 1 0 115 true) = .ok (info 0) ∧
    plainSections (tiny 1 0 115 true) (info 0) = false :=
  ⟨reads_ok (by decide +kernel),by decide +kernel⟩

/-- The flagged section has only ten bytes, too few for an ELF64 compression header. -/
theorem truncated_control : Malformed (tiny 1 8 120) (info 2048) := by
  refine .contents (s := (info 2048).sections[1]) (by decide +kernel) (by decide +kernel) ?_
  rintro ⟨_,t,run,_⟩
  have bad : LinkFinish.expand (LinkReference.Equivalence.filled (tiny 1 8 120) (info 2048).sections[1]
      (LinkReference.Equivalence.label (tiny 1 8 120) (info 2048) (info 2048).sections[1])) =
      .error "truncated compression header" := by rfl
  rw [bad] at run
  cases run

/-- An out-of-range name offset is still uncompressed. Reference success
and the rewrite checks do not supersede the malformed exclusion. -/
theorem unnamed_control : readInfoAs 8 1 (tiny 10 0 120) = .ok (info 0) ∧
    plainSections (tiny 10 0 120) (info 0) = true ∧ Malformed (tiny 10 0 120) (info 0) := by
  refine ⟨reads_ok (by decide +kernel),by decide +kernel,?_⟩
  exact .unnamed (s := (info 0).sections[1]) (names := (info 0).sections[1])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

#print axioms sample_plain
#print axioms plain_accepted
#print axioms marker_controls
#print axioms stabs_control
#print axioms truncated_control
#print axioms unnamed_control
end bald_input_parse.Sample
