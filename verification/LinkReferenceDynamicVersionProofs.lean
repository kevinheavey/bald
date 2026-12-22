import LinkReferenceDynamicProofs

/-! Distinct versions of the same spelling share a hash key. The row
index must select the right version in the file and in the resolver. -/
namespace LinkReference.Dynamic
open Relr.Dynamic

variable {j : Job} {b : ByteArray} {i : Nat}

theorem expectedImport {m : Map} {imp : Import} (row : j.imports[i]? = some imp) :
    (expected j m)[i+1]? = some ⟨imp.name,(if j.weakImports.contains imp then 32 else 16)+imp.kind,0,0,0⟩ := by
  have lt := (List.getElem?_eq_some_iff.mp row).1
  simp only [expected,symbols,List.getElem?_map]
  rw [List.getElem?_append_left (by simp [lt])]
  simp [row]

theorem expectedVersion {imp : Import} (row : j.imports[i]? = some imp) :
    j.versions.entries[i+1]? =
      some (imp.version.map fun v => Version.mk v false (some imp.provider)) := by
  have lt := (List.getElem?_eq_some_iff.mp row).1
  unfold Job.versions Versions.entries
  rw [List.getElem?_append_left (by simp [lt])]
  simp [row]

theorem importRow {o : Dso} {m : Map} {extra : List (Option Request)}
    (pub : PublishesAt j o m extra) {imp : Import} (row : j.imports[i]? = some imp) :
    o.raw[i+1]? = some ⟨imp.name,(if j.weakImports.contains imp then 32 else 16)+imp.kind,0,0,0⟩ := by
  obtain ⟨_,_,raw,_⟩ := pub
  rw [raw]
  exact expectedImport row

/-- The decoded symbol at the input import's assigned index requests
its exact version. Its requirement names the chosen provider. -/
theorem publishedVersion {o : Dso} {m : Map} {extra : List (Option Request)}
    (pub : PublishesAt j o m extra) {imp : Import} (row : j.imports[i]? = some imp) :
    o.vers.entries[i+1]? =
      some (imp.version.map fun v => Version.mk v false (some imp.provider)) ∧
    ∃ s, o.symbols[i+1]? = some s ∧ s.defined = false ∧
      s.name = imp.name ∧ s.versionName = imp.version := by
  have ⟨_,_,_,vers,_⟩ := pub
  have r := importRow (o := o) pub row
  have v : o.vers.entries[i+1]? =
      some (imp.version.map fun v => Version.mk v false (some imp.provider)) := by
    rw [show o.vers.entries = _ from vers]
    exact expectedVersion row
  refine ⟨v,?_⟩
  simp only [Dso.symbols,symbolsOf,List.getElem?_map,List.indexed,List.getElem?_indexedFrom,
    r,Option.map_some,Nat.zero_add]
  cases h : imp.version <;> simp [interpret,v,h]

theorem importVersion (c : Certificate j b) {imp : Import} (row : j.imports[i]? = some imp) :
    c.obj.vers.entries[i+1]? =
      some (imp.version.map fun v => Version.mk v false (some imp.provider)) ∧
    ∃ s, c.obj.symbols[i+1]? = some s ∧ s.defined = false ∧
      s.name = imp.name ∧ s.versionName = imp.version :=
  publishedVersion c.published row

/-- For each export the reader recovers both the version name and
whether the row is non-default. Its name occurs in a Verdef record. -/
theorem exportVersion (c : Certificate j b) {s : Export} (row : j.exports[i]? = some s) :
    c.obj.vers.entries[j.imports.length+1+i]? = some s.version ∧
    ∀ v, s.version = some v → v.name ∈ c.obj.vers.definitions := by
  obtain ⟨_,_,_,entries,defs,_⟩ := c.published
  constructor
  · rw [show c.obj.vers.entries = _ from entries]
    unfold Job.versions Versions.entries
    rw [List.getElem?_append_right (by simp)]
    simp [row]
  · intro v hv
    rw [show c.obj.vers.definitions = _ from defs]
    apply List.mem_eraseDups.mpr
    apply List.mem_append_right
    have own := c.definitions s (List.mem_of_getElem? row) v (by simp [hv])
    exact List.mem_filterMap.mpr ⟨s.version,List.mem_map.mpr
      ⟨s,List.mem_of_getElem? row,rfl⟩,by simp [hv,own]⟩

end LinkReference.Dynamic
