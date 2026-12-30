import LinkReferenceMalformed

/-! A check that rules out every reason in `Malformed`, for the objects of examples. -/
namespace MalformedCheck
open LinkReference LinkReference.Equivalence
open Relr.Elf (number)
open Relr.Elf.Objects (FileInfo Section crelKind)

/-- The table of names starts and ends with a zero byte. -/
def closed (b : ByteArray) (s : Section) : Bool := s.size != 0 && Relr.Elf.bytes b s.start == 0 && Relr.Elf.bytes b (s.start+s.size-1) == 0

/-- The rows name symbols that exist, and places inside the section. -/
def inside (f : FileInfo) (t : Section) (rows : List LinkCrel.Record) : Bool := rows.all fun x => x.symbol < f.symbols.size && x.offset ≤ t.size

/-- A group is signed by a symbol that exists, and its members are sections. -/
def grouped (b : ByteArray) (f : FileInfo) (s : Section) : Bool :=
  s.kind != 17 || (s.info < f.symbols.size && (List.range (s.size/4)).all fun j =>
    s.size < 4*j+8 || (number b (s.start+4+4*j) 4 != 0 && number b (s.start+4+4*j) 4 < f.sections.size))

def fine (b : ByteArray) (f : FileInfo) (s : Section) : Bool :=
  (match f.sections[Relr.Elf.Objects.sectionNames b]? with | some t => headerField b s 0 4 < t.size | none => true) &&
  (headerField b s 48 8 == 0 || headerField b s 48 8 % 2^32 != 0) &&
  (s.flags &&& 0x80 == 0 || s.link < f.sections.size) &&
  (!s.relocations || (s.info != 0 && !(f.sections[s.info]?.all unwritten) && s.link == f.table)) &&
  s.kind != 9 && grouped b f s && s.kind != crelKind && (s.kind != 4 || (s.stride == 24 && s.size % 24 == 0)) &&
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
  | signature m kind _ h =>
    have := each m
    simp only [fine,Bool.and_eq_true] at this
    have := this.1.1.1.1.2
    simp only [grouped,kind,bne_self_eq_false,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at this
    omega
  | @member g j m kind long h =>
    have := each m
    simp only [fine,Bool.and_eq_true] at this
    have := this.1.1.1.1.2
    simp only [grouped,kind,bne_self_eq_false,Bool.false_or,Bool.and_eq_true] at this
    have := List.all_eq_true.mp this.2 j (List.mem_range.mpr (by omega))
    simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at this
    omega
  | contents m packed_ =>
    have := each m
    simp only [fine,Bool.and_eq_true] at this
    have := this.1.2
    simp [packed_] at this

#print axioms clean_sound
end MalformedCheck
