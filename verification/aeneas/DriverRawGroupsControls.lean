import DriverRawGroups
import ObjectWitness

/-! Exercise the regular directory and translated header reader on the
assembler object from ObjectWitness, changing PLT32 to PC32. -/
open Aeneas Aeneas.Std Result ParseRun LinkBytes
namespace bald_input_parse.DriverRawGroups.Controls
open LinkReference.Equivalence.DriverGnuDomain
open Sample
open Relr.Elf.Objects (readInfoAs)

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

private def pc := sampleFile.set! 160 2

theorem regular_pc : regular pc = true := by decide +kernel

/-- Mutate the zero-sized .bss header to SHT_GROUP, then separately set
SHF_EXCLUDE on .text without disturbing its low flags. -/
theorem rejected :
    regular (pc.set! (232 + 4*64 + 4) 17) = false ∧
    regular (pc.set! (232 + 64 + 11) 128) = false ∧
    (Relr.Elf.number (pc.set! (232 + 64 + 11) 128) (232 + 64 + 8) 8).testBit 31 = true := by
  decide +kernel

private theorem info : readInfoAs 8 1 pc = .ok sampleInfo := by
  have good : (match readInfoAs 8 1 pc with | .ok f => decide (f = sampleInfo) | .error _ => false) = true :=
    by decide +kernel
  split at good
  · rename_i h; rw [h,of_decide_eq_true good]
  · cases good

/-- A real parse_headers success. object_accepts allows Ok None, so we
inspect the directory before the optional early exit. -/
theorem headers (wide : System.Platform.numBits = 64) (par : bald_par.Par) :
    ∃ (d : Slice Std.U8) (hs : bald_input_parse_tables.Headers), bytes d.val = pc ∧
      bald_input_parse_tables.parse_headers (σ := World) par storage (toStr "pc.o") d = ok (.Ok hs) ∧
      hs.sections.val.length = 8 ∧
      ∀ x ∈ hs.sections.val, x.sh_type.val ≠ 17 ∧ x.sh_flags.val.testBit 31 = false := by
  have := quiet
  have := quiet_tables
  have := quiet_classes
  have := quiet_contents
  let data : List Std.U8 := pc.data.toList.map fun b => ⟨b.toBitVec⟩
  have len : data.length = 744 := by decide +kernel
  have max : 2^32 ≤ Std.Usize.max := by simp [Std.Usize.max,Std.Usize.numBits,wide]
  let d := Slice.from data (by omega)
  have val : d.val = data := Slice.from_val _ _
  have eq : bytes d.val = pc := by
    have same_ : data.map raw = pc.data.toList := by
      simp only [data,List.map_map]
      exact List.map_id _
    rw [val,bytes,same_]
    apply ByteArray.ext
    simp
  obtain ⟨_,run⟩ := object_accepts (σ := World) layouts relas ids (par := par)
    (storage := storage) (nm := toStr "pc.o") (d := d) (f := sampleInfo)
    (options := { lld := false, cache := none, lto := .Probe, cache_key := none, prehashed_globals := none })
    rfl gnu (by rw [val,len]; omega) (fun asked there => keyless_rows rfl asked there)
    (blames wide) (by rw [eq]; exact info) (by rw [eq]; exact clean_sound (by decide +kernel))
  unfold object_file at run
  peel run with b _b
  skip run with _b
  peel run with owner _owner
  peel run with hashing _hash
  peel run with keys _keys
  peel run with r parse
  pass run with hs e
  subst e
  have reg : regular (bytes d.val) = true := by rw [eq]; exact regular_pc
  have cast := headers_ok layouts (directory reg).1 parse
  refine ⟨d,hs,eq,parse,by rw [cast.count,eq]; decide +kernel,?_⟩
  intro x mem
  obtain ⟨i,slot⟩ := List.mem_iff_getElem?.mp mem
  have h := physical reg cast slot
  exact ⟨h.1,h.2.2⟩

#print axioms regular_pc
#print axioms rejected
#print axioms headers
end bald_input_parse.DriverRawGroups.Controls
