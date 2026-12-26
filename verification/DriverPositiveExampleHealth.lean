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
  simp only [clean,Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨size,two⟩,one⟩,named⟩,names⟩,strings⟩,ordered⟩,symbols⟩,sections⟩,apart⟩ := h
  have each {s} (m : s ∈ f.sections) : fine b f s = true := List.all_eq_true.mp sections s (Array.mem_toList_iff.mpr m)
  -- Split the section check once for all the ways a section can be malformed.
  simp only [fine,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne,
    decide_eq_true_eq,Bool.not_eq_true'] at each
  have kinds {s} (m : s ∈ f.sections) := (each m).1.1.1
  have header {s} (m : s ∈ f.sections) := (kinds m).1.1.1
  have linked {s} (m : s ∈ f.sections) (rel : s.relocations = true) :=
    (header m).2.resolve_left (by simp [rel])
  have symbol {s} (m : s ∈ f.symbols) := List.all_eq_true.mp symbols s (Array.mem_toList_iff.mpr m)
  intro bad
  cases bad with
  | huge h => exact Nat.not_le_of_lt size h
  | marked h => exact h.elim two one
  | sectionNames _ at_ h =>
    rw [at_] at names
    simp only [Bool.and_eq_true] at names
    rcases h with h | h
    · exact h (by simpa using names.1)
    · exact h (closed_ok names.2)
  | unnamed m _ at_ h =>
    have bound := (header m).1.1.1
    rw [at_] at bound
    exact Nat.not_le_of_lt (of_decide_eq_true bound) h
  | nameless _ none_ => exact named none_
  | alignment m ne h => exact ((header m).1.1.2.resolve_left ne) h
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
  | order m flag h => exact Nat.not_le_of_lt ((header m).1.2.resolve_left flag) h
  | target m rel h =>
    have target := (linked m rel).1
    exact h.elim target.1 (Bool.eq_false_iff.mp target.2)
  | shared m m' ne rel rel' h =>
    have row := List.all_eq_true.mp apart _ (Array.mem_toList_iff.mpr m)
    have := List.all_eq_true.mp row _ (Array.mem_toList_iff.mpr m')
    simp [ne,rel,rel',h] at this
  | unlinked m rel h => exact h (linked m rel).2
  | implicit m kind => exact (kinds m).1.1.2 kind
  | stride m kind h =>
    have valid := (each m).1.1.2.resolve_left (fun ne => ne kind)
    exact h.elim (fun ne => ne valid.1) (fun ne => ne valid.2)
  | compact m kind => exact (kinds m).2 kind
  | @outside r s rs x m at_ _ rows here h =>
    have check := (each m).2
    rw [at_] at check
    have both := Bool.and_eq_true_iff.mp check
    have all : inside f s rs = true := by
      rcases rows with ⟨kind,rfl⟩ | run
      · have := both.1; simpa [kind] using this
      · have := both.2; rw [run] at this; exact this
    have bounds := inside_ok all here
    exact h.elim (Nat.not_le_of_lt bounds.1) (Nat.not_lt_of_ge bounds.2)
  | signature m kind => exact (kinds m).1.2 kind
  | member m kind => exact (kinds m).1.2 kind
  | contents m packed_ => exact Bool.eq_false_iff.mp (each m).1.2 packed_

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
  have := List.all_eq_true.mp all r (Array.mem_toList_iff.mpr m)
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
    simpa using List.all_eq_true.mp plain a (Array.mem_toList_iff.mpr m)
  intro bad
  cases bad with
  | damaged m present h =>
    rcases valid _ m with ok | empty
    · exact ok.fit h
    · exact present (by rw [empty]; rfl)
  | narrow m n rule _ lt =>
    have all := List.all_eq_true.mp width _ (Array.mem_toList_iff.mpr m)
    have := List.all_eq_true.mp all _ (Array.mem_toList_iff.mpr n)
    simp only [rule,Option.all_some,decide_eq_true_eq] at this
    exact Nat.not_lt_of_ge this lt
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
