import ObjectModel
import ObjectSample

/-! Every condition of `object_accepts` holds for a real object, so the theorem is not empty. -/
open Aeneas Aeneas.Std Result LinkBytes
namespace bald_input_parse.Sample

/-- Bald accepts the object in the world of `ObjectModel`. -/
theorem sample_accepted (wide : System.Platform.numBits = 64) (different : Different) (addressed : Addressed) (par) :
    ∃ (d : Slice Std.U8) (o : _), d.val = sample ∧ object_file (σ := World) par () (toStr "t.o") d
      { lld := false, cache := none, lto := .Probe, cache_key := none, prehashed_globals := none } = ok (.Ok o) := by
  have := quiet different addressed
  have := quiet_tables
  have := quiet_classes
  have := quiet_contents
  have size : sample.length = 744 := by decide +kernel
  have max : 2^32 ≤ Std.Usize.max := by simp [Std.Usize.max,Std.Usize.numBits,wide]
  have val : (Slice.from sample (by omega)).val = sample := Slice.from_val _ _
  obtain ⟨o,run⟩ := object_accepts (σ := World) layouts relas ids (par := par) (storage := ()) (nm := toStr "t.o") (d := .from sample (by omega)) (f := sampleInfo)
    (options := { lld := false, cache := none, lto := .Probe, cache_key := none, prehashed_globals := none }) rfl rfl
    (by rw [val,size]; omega) (fun asked there => keyless_rows rfl asked there) (blames wide different) (by rw [val]; exact sample_info) (by rw [val]; exact sample_sound)
  exact ⟨_,o,val,run⟩

#print axioms sample_accepted
end bald_input_parse.Sample
