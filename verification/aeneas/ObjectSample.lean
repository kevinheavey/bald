import LinkBytes
import LinkReferenceRefusal
import MalformedCheck

/-! A real object that is not `Malformed`. GNU as made its 744 bytes from `.globl f; .text; f: call g; ret`. -/
open Aeneas Aeneas.Std Result LinkBytes
open Relr.Elf.Objects (readInfoAs FileInfo Section crelKind)
open LinkReference LinkReference.Equivalence
namespace bald_input_parse.Sample
set_option maxRecDepth 16384

def sampleFile : ByteArray := ⟨#[
  127,69,76,70,2,1,1,0,0,0,0,0,0,0,0,0,1,0,62,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,232,0,0,
  0,0,0,0,0,0,0,0,0,64,0,0,0,0,0,64,0,8,0,7,0,232,0,0,0,0,195,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,1,0,0,0,16,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,16,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,102,0,103,0,0,0,0,1,0,0,0,0,0,0,0,4,0,0,0,2,0,0,0,252,255,255,255,255,
  255,255,255,0,46,115,121,109,116,97,98,0,46,115,116,114,116,97,98,0,46,115,104,115,116,114,116,97,98,0,46,
  114,101,108,97,46,116,101,120,116,0,46,100,97,116,97,0,46,98,115,115,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,32,0,0,0,1,0,0,0,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,64,0,0,0,0,0,0,0,6,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,27,0,0,0,4,0,0,0,64,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,152,0,0,0,0,0,0,0,24,0,0,0,0,0,0,0,5,0,0,0,1,0,0,0,8,0,0,0,0,0,0,0,24,0,0,0,0,
  0,0,0,38,0,0,0,1,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,70,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,44,0,0,0,8,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  70,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,2,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,72,0,0,0,0,0,0,0,72,0,0,0,0,0,0,0,6,0,0,0,1,0,0,0,8,0,0,
  0,0,0,0,0,24,0,0,0,0,0,0,0,9,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,144,0,0,0,0,0,0,0,
  5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,17,0,0,0,3,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,176,0,0,0,0,0,0,0,49,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0]⟩

def sample : List Std.U8 := sampleFile.data.toList.map fun b => ⟨b.toBitVec⟩

/-- The kernel reads the array much faster than the list. -/
theorem sample_file : bytes sample = sampleFile := by
  have same : sample.map raw = sampleFile.data.toList := by
    simp only [sample,List.map_map]
    exact List.map_id _
  rw [bytes,same]
  apply ByteArray.ext
  simp

def sampleInfo : FileInfo where
  sections := #[⟨0,0,0,0,0,0,0,0⟩, ⟨1,1,6,64,6,0,0,0⟩, ⟨2,4,64,152,24,5,1,24⟩, ⟨3,1,3,70,0,0,0,0⟩, ⟨4,8,3,70,0,0,0,0⟩, ⟨5,2,0,72,72,6,1,24⟩,
    ⟨6,3,0,144,5,0,0,0⟩, ⟨7,3,0,176,49,0,0,0⟩]
  table := 5
  symbols := #[⟨[],0,0,0,0,0⟩, ⟨[102],1,16,0,0,0⟩, ⟨[103],0,16,0,0,0⟩]

deriving instance DecidableEq for Section, Relr.Elf.Objects.Symbol, FileInfo

theorem sample_info : readInfoAs 8 1 (bytes sample) = .ok sampleInfo := by
  rw [sample_file]
  have good : (match readInfoAs 8 1 sampleFile with | .ok f => decide (f = sampleInfo) | .error _ => false) = true := by decide +kernel
  split at good
  · rename_i h; rw [h,of_decide_eq_true good]
  · cases good

export MalformedCheck (clean clean_sound)

theorem sample_sound : ¬Malformed (bytes sample) sampleInfo := by
  rw [sample_file]
  exact clean_sound (by decide +kernel)

#print axioms sample_sound
/-- A check that rules out what only LLD mode refuses: each alignment is a power of two or zero, bindings are known, and there are no
tentative definitions, groups or versions. -/
def strict (b : ByteArray) (f : FileInfo) : Bool :=
  f.sections.toList.all (fun s => (headerField b s 48 8 == 0 || (List.range 32).any fun n => headerField b s 48 8 == 2^n) && s.kind != 17 && s.kind != 0x6fffffff) &&
  f.symbols.toList.all fun s => decide (s.binding < 3) && s.sect != LinkIndex.inputCommon

theorem strict_sound {b : ByteArray} {f : FileInfo} (h : strict b f = true) (sound : ¬Malformed b f) : ¬Refusal true b f := by
  simp only [strict,Bool.and_eq_true] at h
  have each {s} (m : s ∈ f.sections) := List.all_eq_true.mp h.1 s (by simpa using m)
  have symbol {s} (m : s ∈ f.symbols) := List.all_eq_true.mp h.2 s (by simpa using m)
  simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne,List.any_eq_true,List.mem_range,decide_eq_true_eq] at each symbol
  intro bad
  cases bad with
  | malformed h => exact sound h
  | alignment _ m odd some_ =>
    obtain zero | ⟨n,small,is⟩ := (each m).1.1
    · exact some_ zero
    · exact odd n small is
  | binding _ m low _ => have := (symbol m).1; omega
  | common _ m is _ => exact (symbol m).2 is
  | versions _ m _ is => exact (each m).2 is
  | group _ m is _ => exact (each m).1.2 is

theorem sample_strict : ¬Refusal true (bytes sample) sampleInfo := by
  refine strict_sound ?_ sample_sound
  rw [sample_file]
  decide +kernel

#print axioms sample_strict
end bald_input_parse.Sample
