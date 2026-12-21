import LinkReferenceDynamicComparePointers

/-! Match logical dynamic symbol numbers to the physical permutation
in each image. A repeated name may have several versions. The GNU
driver can also emit absolute labels for the version definitions. -/
namespace LinkReference.Dynamic.Publication.Program
open Relr.Dynamic Relr.Elf Compare

def indices (j : Job) := List.range (1+j.imports.length+j.exports.length)

def ordinal (j : Job) (o : Dso) (i : Nat) :=
  if i == 0 then 0 else
  let name := (j.imports.map Import.name ++ j.exports.map (·.name))[i-1]?
  let ver := j.versions.entries[i]?.join
  o.raw.indexed.findIdx fun (k,r) =>
    some r.name == name && o.vers.entries[k]?.join == ver &&
    (r.shndx == 0) == (i ≤ j.imports.length)

def slots (j : Job) (o : Dso) := (indices j).map (ordinal j o)

/-- A synthetic version label must have exactly the GNU ABS encoding.
It cannot stand in for a user definition, use storage or carry a size. -/
def label (j : Job) (o : Dso) (k : Nat) :=
  (o.raw[k]?).any fun r =>
    r.shndx == 0xfff1 && r.info == 17 && r.visibility == 0 && r.value == 0 &&
    (Provider.image o).size k == 0 && j.versions.definitions.contains r.name &&
    o.vers.entries[k]?.join == some ⟨r.name,false,none⟩

def labels (j : Job) (o : Dso) := (List.range o.raw.length).filter (label j o)

def word (o : Dso) (k : Nat) :=
  match o.dir.ts.lookup 0x6ffffff0 with
  | none => if k == 0 then 0 else 1
  | some p => peek 2 o.mem (p+2*k)

/-- Index numbers of imports are local to a file. Preserve the reserved
indices, hidden bits and the entire partition into version classes. -/
def Versioned (j : Job) (o : Dso) (i k : Nat) :=
  let expected := fun n => (j.versions.indices[n]?).getD 0
  let x := expected i
  let y := word o k
  o.vers.entries[k]? = j.versions.entries[i]? ∧
  x/32768 = y/32768 ∧ min (x%32768) 2 = min (y%32768) 2 ∧
  (j.imports.length < i → x = y) ∧
  ∀ a ∈ indices j, (x%32768 = expected a%32768 ↔ y%32768 = word o (ordinal j o a)%32768)

def Row (j : Job) (o : Dso) (i k : Nat) :=
  k < o.raw.length ∧ (i = 0 ↔ k = 0) ∧ Versioned j o i k ∧
  ∃ r ∈ o.raw[k]?.toList,
    if i = 0 then r = ⟨[],0,0,0,0⟩ ∧ (Provider.image o).size k = 0
    else if i ≤ j.imports.length then
      ∃ s ∈ j.imports[i-1]?.toList,
        r = ⟨s.name,(if j.weakImports.contains s then 32 else 16)+s.kind,0,0,0⟩ ∧
        (Provider.image o).size k = 0
    else
      ∃ e ∈ j.exports[i-1-j.imports.length]?.toList,
        k ∈ publicIndices o.symbols ∧ r.name = e.name ∧ r.info = e.info ∧ r.visibility = e.other ∧
        0 < r.shndx ∧ r.shndx < 0xff00 ∧ (Provider.image o).size k = e.size ∧
        ∃ p ∈ j.pieces, e.sect = p.sec.index ∧ e.value+e.size ≤ p.sec.size ∧
          (Compare.address o e).toOption = some (r.value-e.value)

/-- Every physical row has a source. Absolute labels, when present,
are unique and may only name declared versions. -/
def Table (j : Job) (o : Dso) :=
  o.dir.soname = j.soname ∧ o.dir.needed = j.needed ∧
  j.versions.tableMatches o ∧ o.vers.definitions = j.versions.definitions ∧
  o.vers.requirements.Perm j.versions.required ∧ o.vers.weakRequirements = [] ∧
  (slots j o ++ labels j o).Perm (List.range o.raw.length) ∧
  ((labels j o).map fun i => o.raw[i]?.map DynSym.name).Nodup ∧
  ∀ i ∈ indices j, Row j o i (ordinal j o i)

instance (j o i k) : Decidable (Versioned j o i k) := by
  unfold Versioned
  infer_instance

instance (j o i k) : Decidable (Row j o i k) := by
  unfold Row
  infer_instance

instance (j o) : Decidable (Table j o) := by
  unfold Table
  infer_instance

variable {j : Job} {o t : Dso} {i k : Nat}

theorem published (h : Table j o) (used : i ∈ indices j) : Row j o i (ordinal j o i) :=
  h.2.2.2.2.2.2.2.2 i used

theorem accounted (h : Table j o) (present : k < o.raw.length) :
    (∃ i ∈ indices j, ordinal j o i = k) ∨ label j o k := by
  have mem := h.2.2.2.2.2.2.1.mem_iff.mpr (List.mem_range.mpr present)
  rcases List.mem_append.mp mem with a|b
  · exact .inl (List.mem_map.mp a)
  exact .inr (List.mem_filter.mp b).2

theorem searchable (h : Table j o) (used : i ∈ indices j) (defn : j.imports.length < i) :
    let k := ordinal j o i
    ∃ e, j.exports[i-1-j.imports.length]? = some e ∧
      ∃ tables, HashIndex.decode o.src.bytes o.dir.ss o.dir.ts = .ok (o.raw.length,tables) ∧
        tables ≠ [] ∧ ∀ t ∈ tables,
          k ∈ t.candidates (o.raw.map DynSym.name) (publicIndices o.symbols) e.name := by
  obtain ⟨r,entry,spec⟩ := (published h used).2.2.2
  rw [ite_eq_right (by omega),ite_eq_right (by omega)] at spec
  obtain ⟨e,pos,pub,name,_⟩ := spec
  obtain ⟨ts,read,ne,found⟩ := (indexed o).lookup
  refine ⟨e,by simpa using pos,ts,read,ne,fun t ht => (found t ht _ _).mpr ⟨pub,?_⟩⟩
  have row : o.raw[ordinal j o i]? = some r := by simpa using entry
  simp [row,name]

theorem distinct (h : Table j o) : (slots j o).Nodup :=
  (List.nodup_append.mp (h.2.2.2.2.2.2.1.nodup_iff.mpr List.nodup_range)).1

theorem versions (a : Table j o) (b : Table j t) (hi : i ∈ indices j) (hk : k ∈ indices j) :
    let x := fun n => word o (ordinal j o n)
    let y := fun n => word t (ordinal j t n)
    o.vers.entries[ordinal j o i]? = t.vers.entries[ordinal j t i]? ∧
    x i/32768 = y i/32768 ∧ min (x i%32768) 2 = min (y i%32768) 2 ∧
    (x i%32768 = x k%32768 ↔ y i%32768 = y k%32768) := by
  obtain ⟨p,q,r,_,s⟩ := (published a hi).2.2.1
  obtain ⟨u,v,w,_,x⟩ := (published b hi).2.2.1
  exact ⟨p.trans u.symm,q.symm.trans v,r.symm.trans w,(s k hk).symm.trans (x k hk)⟩

end LinkReference.Dynamic.Publication.Program
