import LinkBytes
import LinkReferenceRefusal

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

/-! # A check that rules out every reason in `Malformed` -/

/-- The table of names starts and ends with a zero byte. -/
def closed (b : ByteArray) (s : Section) : Bool := s.size != 0 && Relr.Elf.bytes b s.start == 0 && Relr.Elf.bytes b (s.start+s.size-1) == 0

/-- The rows name symbols that exist, and places inside the section. -/
def inside (f : FileInfo) (t : Section) (rows : List LinkCrel.Record) : Bool := rows.all fun x => x.symbol < f.symbols.size && x.offset ≤ t.size

def fine (b : ByteArray) (f : FileInfo) (s : Section) : Bool :=
  (match f.sections[Relr.Elf.Objects.sectionNames b]? with | some t => headerField b s 0 4 < t.size | none => true) &&
  (headerField b s 48 8 == 0 || headerField b s 48 8 % 2^32 != 0) &&
  (s.flags &&& 0x80 == 0 || s.link < f.sections.size) &&
  (!s.relocations || (s.info != 0 && !(f.sections[s.info]?.all unwritten) && s.link == f.table)) &&
  s.kind != 9 && s.kind != 17 && s.kind != crelKind && (s.kind != 4 || (s.stride == 24 && s.size % 24 == 0)) &&
  !packed (LinkReference.Equivalence.filled b s (LinkReference.Equivalence.label b f s)) &&
  match f.sections[s.info]? with
  | some t => (s.kind != 4 || inside f t ((List.range (s.size/24)).map fun i => StaticRelocations.row b (s.start+24*i))) &&
      match StaticRelocations.records b f s with | .ok rs => inside f t rs | .error _ => true
  | none => true

def clean (b : ByteArray) (f : FileInfo) : Bool :=
  b.size < 2^32 - 1 && Relr.Elf.bytes b 14 != 2 && Relr.Elf.bytes b 15 != 1 && Relr.Elf.Objects.sectionNames b != 0 &&
  (match f.sections[Relr.Elf.Objects.sectionNames b]? with | some s => s.kind == 3 && closed b s | none => true) &&
  (match f.sections[f.table]? with | some t => (match f.sections[t.link]? with | some s => closed b s | none => true) | none => true) &&
  LinkObjects.orderedBindings f && f.symbols.toList.all (fun s => s.name != LinkReserved.ascii "__gnu_lto_slim" && (s.binding != 0 || !LinkIndex.isCommon s.sect)) &&
  f.sections.toList.all (fine b f) &&
  f.sections.toList.all fun r => f.sections.toList.all fun s => r.index == s.index || !r.relocations || !s.relocations || r.info != s.info

theorem closed_ok {b s} (h : closed b s = true) : Enclosed b s := by
  simpa [closed,Enclosed,and_assoc] using h

theorem inside_ok {f t rows x} (h : inside f t rows = true) (m : x ∈ rows) : x.symbol < f.symbols.size ∧ x.offset ≤ t.size := by
  simpa using List.all_eq_true.mp h x m

theorem clean_sound {b : ByteArray} {f : FileInfo} (h : clean b f = true) : ¬Malformed b f := by
  simp only [clean,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨size,two⟩,one⟩,named⟩,names⟩,strings⟩,ordered⟩,symbols⟩,sections⟩,apart⟩ := h
  have each {s} (m : s ∈ f.sections) : fine b f s = true := List.all_eq_true.mp sections s (by simpa using m)
  have symbol {s} (m : s ∈ f.symbols) := List.all_eq_true.mp symbols s (by simpa using m)
  have named : Relr.Elf.Objects.sectionNames b ≠ 0 := by simpa using named
  intro bad
  cases bad with
  | huge h => simp at size; omega
  | marked h => rcases h with h | h <;> simp [h] at two one
  | sectionNames _ at_ h =>
    rw [at_] at names
    simp only [Bool.and_eq_true] at names
    rcases h with h | h
    · exact h (by simpa using names.1)
    · exact h (closed_ok names.2)
  | unnamed m _ at_ h =>
    have := each m
    simp only [fine,at_,Bool.and_eq_true,decide_eq_true_eq] at this
    omega
  | nameless _ none_ => exact named none_
  | alignment m ne h =>
    have := each m
    simp only [fine,Bool.and_eq_true] at this
    simp [ne,h] at this
  | symbolNames _ at_ at' _ h =>
    rw [at_] at strings
    dsimp only at strings
    rw [at'] at strings
    exact h (closed_ok strings)
  | mixed _ h => rw [h] at ordered; cases ordered
  | localCommon at_ _ loc h =>
    have := symbol (Array.mem_of_getElem? at_)
    simp [loc,h] at this
  | slim m name_ => have := symbol m; simp [name_] at this
  | order m flag h =>
    have := each m
    simp only [fine,Bool.and_eq_true] at this
    have := this.1.1.1.1.1.1.1.2
    simp [flag] at this
    omega
  | target m rel h =>
    have := each m
    simp only [fine,Bool.and_eq_true] at this
    have := this.1.1.1.1.1.1.2
    rcases h with h | h <;> simp [rel,h] at this
  | shared m m' ne rel rel' h =>
    have := List.all_eq_true.mp (List.all_eq_true.mp apart _ (by simpa using m)) _ (by simpa using m')
    simp [ne,rel,rel',h] at this
  | unlinked m rel h =>
    have := each m
    simp only [fine,Bool.and_eq_true] at this
    have := this.1.1.1.1.1.1.2
    simp [rel,h] at this
  | implicit m kind => have := each m; simp [fine,kind] at this
  | stride m kind h =>
    have := each m
    simp only [fine,Bool.and_eq_true] at this
    have := this.1.1.2
    rcases h with h | h <;> simp [kind,h] at this
  | compact m kind => have := each m; simp [fine,kind] at this
  | @outside r s rs x m at_ _ rows here h =>
    have := each m
    simp only [fine,at_,Bool.and_eq_true] at this
    have all : inside f s rs = true := by
      rcases rows with ⟨kind,rfl⟩ | run
      · have := this.2.1; simpa [kind] using this
      · have := this.2.2; rw [run] at this; exact this
    have := inside_ok all here
    omega
  | signature m kind => have := each m; simp [fine,kind] at this
  | member m kind => have := each m; simp [fine,kind] at this
  | contents m packed_ =>
    have := each m
    simp only [fine,Bool.and_eq_true] at this
    have := this.1.2
    simp [packed_] at this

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
