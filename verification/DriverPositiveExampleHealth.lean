import LinkReferenceSystemEquivalence

/-! A sufficient check for the two input-side excuses. Adapted from
aeneas/ObjectSample.clean_sound so the claim can run without translated Rust.
Also require every relocation table to target a loaded section. -/
namespace LinkReference.Equivalence.DriverPositiveExample
open Relr.Elf.Objects (readInfoAs FileInfo Section crelKind)
open SystemLink.Meaning (Case Selection)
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

def loadedTargets (f : FileInfo) : Bool :=
  f.sections.toList.all fun r => !r.relocations ||
    (f.sections[r.info]?).all fun s => s.flags &&& 2 != 0

def Healthy (b : ByteArray) : Prop :=
  ∃ f, readInfoAs 8 1 b = .ok f ∧ clean b f = true ∧ loadedTargets f = true

theorem Healthy.fit {b} (h : Healthy b) : ¬ Unfit b := by
  obtain ⟨f,read,ok,_⟩ := h
  exact fun bad => clean_sound ok (bad f read)

theorem Healthy.loaded {b f} (h : Healthy b) (read : readInfoAs 8 1 b = .ok f) : ¬ Strays b f := by
  obtain ⟨g,e,_,all⟩ := h
  cases Except.ok.inj (e.symm.trans read)
  rintro ⟨r,m,rel,s,at_,flag,_⟩
  have := List.all_eq_true.mp all r (by simpa using m)
  simp [rel,at_,flag] at this

def fullWidth (p : Selection) : Bool :=
  p.atoms.toList.all fun a => a.data.relocs.toList.all fun r =>
    (p.options.machine.rule r.code).all fun rule => 4 ≤ rule.width

theorem required {p : Selection}
    (valid : ∀ f ∈ p.link.source.files, Healthy f.bytes ∨ f.bytes = ByteArray.empty)
    (width : fullWidth p = true)
    (plain : p.atoms.toList.all (fun a => !Case.mergeable a.data) = true)
    (small : (p.atoms.toList.map fun a => a.data.size *
      (if Case.mergeable a.data then a.data.align else 1) + a.data.align).sum < 2^30)
    (few : p.atoms.size + (p.atoms.toList.map (·.data.relocs.size)).sum + p.link.source.globals.size < 2^31)
    (static_ : p.link.source.libraries.toList = [])
    (frames : p.options.frameHeader = false) : ¬ Excused p := by
  have noMerge {a} (m : a ∈ p.atoms) : Case.mergeable a.data ≠ true := by
    simpa using List.all_eq_true.mp plain a (by simpa using m)
  intro bad
  cases bad with
  | damaged m present h =>
    rcases valid _ m with ok | empty
    · exact ok.fit h
    · exact present (by rw [empty]; rfl)
  | narrow m n rule _ lt =>
    have all := List.all_eq_true.mp width _ (by simpa using m)
    have := List.all_eq_true.mp all _ (by simpa using n)
    simp [rule] at this
    omega
  | large h => exact Nat.not_le_of_lt small h
  | mergeable _ m h => exact noMerge m h
  | outside _ _ m h => exact noMerge m h
  | stray m read h =>
    rcases valid _ m with ok | empty
    · exact ok.loaded read h
    · rw [empty] at read
      cases read
  | many h => exact Nat.not_le_of_lt few h
  | copies h => simp [static_] at h
  | twice h => simp [frames] at h

end LinkReference.Equivalence.DriverPositiveExample
