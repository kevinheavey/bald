import LinkReferenceSystemReaderRows

/-! Indices shared by a selected regular object, its two readers and the
ordered active relocation rows. No addresses or output file are needed. -/
namespace LinkReference.Equivalence.DriverPCNumber
open SystemLink Relr.Elf.Objects
open StaticRelocations (encoded expand)

variable {file raw : ObjectFile} {f : FileInfo} {n : Nat} {d : SystemLink.Contribution}

/-- Look up the same slot in the raw object and in the ELF directory.
The directory's stored index comes from the range used by the reader. -/
theorem sectionAt (h : Selected file raw f) (at_ : file.sections[n]? = some d) :
    raw.sections[n]? = some d ∧ d.index = n ∧
    ∃ s, f.sections[n]? = some s ∧ s.index = n ∧ InputSection .x86 file.bytes f s d := by
  rw [h.sections] at at_
  obtain ⟨s,slot,input⟩ := h.retained.reads.sections.2 n d at_
  rw [h.machine] at input
  have idx : s.index = n := by
    have a := slot
    rw [h.retained.decoded.tables.sections,Array.getElem?_map,Array.getElem?_range] at a
    split at a
    · cases a; rfl
    · contradiction
  exact ⟨at_,input.index.trans idx,s,slot,idx,input⟩

theorem uniqueSection (h : Selected file raw f) {m : Nat} {e : SystemLink.Contribution}
    (a : file.sections[n]? = some d) (b : file.sections[m]? = some e)
    (same : d.index = e.index) : n = m :=
  (sectionAt h a).2.1.symm.trans (same.trans (sectionAt h b).2.1)

/-- A non-null raw symbol has the very same slot in the ELF reader.
Use the raw symbol here because binding edits can affect selection. -/
theorem symbolAt (h : Selected file raw f) {y : InputSymbol}
    (at_ : raw.symbols[n]? = some y) (nz : n ≠ 0) :
    ∃ z, f.symbols[n]? = some z ∧ y.name = CoreLink.ofLetters z.name ∧
      y.location = Short.placed z.sect := by
  obtain ⟨lt,eq⟩ := Array.getElem?_eq_some_iff.mp at_
  have bound : n < f.symbols.size := by rw [← h.retained.decoded.count]; exact lt
  have same := h.retained.decoded.symbols n _ (Array.getElem?_eq_getElem bound) nz
  dsimp only at same
  rw [getElem!_pos raw.symbols n lt,eq] at same
  exact ⟨_,Array.getElem?_eq_getElem bound,same.1,same.2.2.2.1⟩

/-- A check on the selected section kinds suffices to discharge expansion
on the older reader. In particular, RELA alone needs no rewritten file. -/
def plain (file : ObjectFile) : Bool :=
  file.sections.toList.all fun d => !(d.kind == crelKind || d.kind == 9)

theorem unchanged (h : Selected file raw f) (ok : plain file = true) :
    expand file.bytes f = .ok (file.bytes,f) := by
  have empty : f.sections.toList.filter encoded = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro s mem
    obtain ⟨i,slot⟩ := List.mem_iff_getElem?.mp mem
    rw [Array.getElem?_toList] at slot
    obtain ⟨lt,_⟩ := Array.getElem?_eq_some_iff.mp slot
    have bound : i < file.sections.size := by rw [h.sections,h.retained.reads.sections.1]; exact lt
    obtain ⟨_,_,t,found,_,input⟩ := sectionAt h (Array.getElem?_eq_getElem bound)
    cases Option.some.inj (found.symm.trans slot)
    have test := List.all_eq_true.mp ok file.sections[i] (by simp)
    apply Bool.eq_false_iff.mp
    simpa only [encoded,← input.kind,Bool.not_eq_true'] using test
  unfold expand
  rw [empty]
  rfl

/-- Indexed lookup, including out-of-range queries. The row number counts
active records across the tables for this section, after dropping NONE. -/
theorem rowAt (h : Selected file raw f) (ok : plain file = true)
    (at_ : file.sections[n]? = some d) (live : d.alloc = true ∨ d.kind = 7) (k : Nat) :
    (directoryRows file.bytes file.bytes f f n)[k]? = d.relocs[k]? := by
  have rows := h.relocations (unchanged h ok) at_ live
  rw [(sectionAt h at_).2.1] at rows
  rw [← rows,Array.getElem?_toList]

/-- A direct input at a specified file number, including its disk origin. -/
structure Direct (disk : CoreLink.Files) (p : Meaning.Selection) (i : Nat)
    (file raw : ObjectFile) (f : FileInfo) : Prop where
  slot : p.link.source.files[i]? = some file
  diskRead : disk.read file.path = some file.bytes
  path : raw.path = file.path
  bytes : raw.bytes = file.bytes
  selected : Selected file raw f
  ordinary : plain file = true
  expanded : expand file.bytes f = .ok (file.bytes,f)

theorem direct {disk : CoreLink.Files} {args : List String} {p : Meaning.Selection} {i : Nat}
    (asks : AsksSystem disk args p) (required : ¬ Excused p)
    (slot : p.link.source.files[i]? = some file) (origin : disk.read file.path = some file.bytes)
    (present : file.bytes.size ≠ 0) (ordinary : plain file = true)
    (read : ObjectFile.read file.path file.bytes = .ok raw) :
    ∃ f, Direct disk p i file raw f := by
  obtain ⟨_,_,o,f,h⟩ := selected_read asks required (Array.mem_of_getElem? slot) present
  cases Except.ok.inj (h.read.symm.trans read)
  exact ⟨f,slot,origin,h.retained.reads.path,h.retained.reads.bytes,h,ordinary,unchanged h ordinary⟩

#print axioms sectionAt
#print axioms uniqueSection
#print axioms symbolAt
#print axioms unchanged
#print axioms rowAt
#print axioms direct

/-- No two successful lookups with the same key can have different indices. -/
theorem uniqueKey {α β : Type} {xs : Array α} {key : α → β} {i j : Nat} {x y : α}
    (distinct : (xs.toList.map key).Nodup)
    (a : xs[i]? = some x) (b : xs[j]? = some y) (same : key x = key y) : i = j := by
  obtain ⟨lt,_⟩ := Array.getElem?_eq_some_iff.mp a
  apply (List.Nodup.getElem?_inj (by simpa using lt) distinct).mp
  rw [List.getElem?_map,List.getElem?_map,Array.getElem?_toList,Array.getElem?_toList,a,b]
  exact congrArg some same

/-- Enumerate with the indices before flattening, so equal records at
different offsets in a row list remain distinguishable. -/
def numbered (xs : Array ObjectFile) : List (Nat × Nat × Nat × Reloc) :=
  xs.toList.zipIdx.flatMap fun (o,i) =>
    o.sections.toList.zipIdx.flatMap fun (c,j) =>
      c.relocs.toList.zipIdx.map fun (r,k) => (i,j,k,r)

theorem numbered_mem {xs : Array ObjectFile} {i j k : Nat} {o : ObjectFile}
    {c : SystemLink.Contribution} {r : Reloc} (a : xs[i]? = some o) (b : o.sections[j]? = some c)
    (e : c.relocs[k]? = some r) : (i,j,k,r) ∈ numbered xs := by
  refine List.mem_flatMap.mpr ⟨(o,i),?_,List.mem_flatMap.mpr ⟨(c,j),?_,List.mem_map.mpr ⟨(r,k),?_,rfl⟩⟩⟩
  all_goals rw [List.mem_zipIdx_iff_getElem?,Array.getElem?_toList]; assumption

#print axioms uniqueKey
#print axioms numbered_mem
end LinkReference.Equivalence.DriverPCNumber
