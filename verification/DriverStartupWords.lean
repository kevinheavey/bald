import DriverStartupApplied
import DriverWrittenWords

/-! Stream 126. A nonempty static Rela range supplies both contents
checks. The resolver address comes from the record itself. -/
namespace SystemLink.Meaning.DriverStartupWords
open DriverStaticProtection

variable {c : Case} {b : ByteArray} {first stop : Nat}

/-- The complete r_info word specifies IRELATIVE with symbol zero.
The destination may lie in the zero-filled part of a load. -/
def Rows (b : ByteArray) (first stop : Nat) : Prop :=
  ∀ off, Relr.Mapping.mapRange ((Short.headers b).map Short.Header.segment)
      b.size first (stop-first) = some off →
    ∀ i < (stop-first)/24, let p := off+24*i
      Short.num b (p+8) 8 = 37 ∧ ∃ h ∈ Short.loads b,
        h.flags &&& 2 = 2 ∧ h.address ≤ Short.num b p 8 ∧
          Short.num b p 8 + 8 ≤ h.address + h.size

def record (b : ByteArray) (off i : Nat) : Entry :=
  let p := off+24*i
  ⟨Short.num b p 8,37,0,Short.num b (p+16) 8⟩

/-- Preserve the order and multiplicity of the records, including each
r_offset and r_addend. The width is the one used by Case.fillable. -/
structure Decoded (c : Case) (b : ByteArray) (first stop : Nat) : Prop where
  nonempty : c.view.entries ≠ []
  location : ∃ off, Relr.Mapping.mapRange c.view.segments b.size first (stop-first) = some off ∧
    c.view.entries = (List.range ((stop-first)/24)).map (record b off)
  each : ∀ e ∈ c.view.entries, e.code = 37 ∧ e.row = 0 ∧
    c.view.machine.request e.code = some .indirect ∧ c.view.written c.bytes e = 8 ∧ Writable c e

private theorem read {f : File} (opened : File.open b (some (first,stop)) = .ok f) :
    Short.Reads b f.view ∧ Short.Started b first stop f.view := by
  unfold File.open at opened
  split at opened
  · rename_i v ok
    cases opened
    exact Short.view_reads ok
  · cases opened

private theorem keepAll {xs : List Nat} {f : Nat → Option Entry} {g : Nat → Entry}
    (keep : ∀ i ∈ xs, f i = some (g i)) : xs.filterMap f = xs.map g := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [List.filterMap_cons,keep i (by simp),List.map_cons]
    exact congrArg (g i :: ·) (ih fun j mem => keep j (List.mem_cons_of_mem _ mem))

theorem decode (opened : File.open b (some (first,stop)) = .ok c.file)
    (ne : first ≠ stop) (rows : Rows b first stop) :
    DriverStartupApplied.Types b c.view first stop 37 ∧ Decoded c b first stop := by
  obtain ⟨reads,started⟩ := read opened
  obtain ⟨_,off,mapped,entries⟩ := started.entries.resolve_left (fun h => ne h.1)
  have raw := rows off (reads.segments ▸ mapped)
  have exactRows : c.view.entries = (List.range ((stop-first)/24)).map (record b off) := by
    rw [Case.view,entries]
    refine keepAll fun i mem => ?_
    dsimp only
    rw [(raw i (List.mem_range.mp mem)).1]
    rfl
  constructor
  · intro pos found i lt
    cases found.symm.trans mapped
    rw [(raw i lt).1]
  refine ⟨?_,⟨off,mapped,exactRows⟩,?_⟩
  · obtain ⟨le,whole⟩ := started.whole
    have pos : (stop-first)/24 ≠ 0 := by omega
    simp [exactRows,pos]
  intro e mem
  rw [exactRows] at mem
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
  obtain ⟨h,load,write,lo,high⟩ := (raw i (List.mem_range.mp hi)).2
  obtain ⟨header,kind⟩ := Short.mem_loads.mp load
  refine ⟨rfl,rfl,?_,?_,h.segment,h.flags,h.align,?_,kind,write,lo,high⟩
  · rw [Case.view,reads.machine]; rfl
  · rw [View.written,Case.view,reads.machine]; rfl
  · rw [Case.view,reads.access]
    exact List.mem_map_of_mem header

/-- One open and one set of byte and permission facts for both conditions. -/
theorem contents (range : c.places.startup = some (first,stop)) (ne : first ≠ stop)
    (opened : File.open b c.places.startup = .ok c.file)
    (lo : c.places.edge["__rela_iplt_start"]? = some first)
    (hi : c.places.edge["__rela_iplt_end"]? = some stop)
    (rows : Rows b first stop) :
    Decoded c b first stop ∧ Table c first stop ∧ c.applied = true ∧
    (c.fillable && c.bindable && c.counted && c.answerable) = true := by
  have ok := opened
  rw [range] at ok
  obtain ⟨types,d⟩ := decode (c := c) ok ne rows
  obtain ⟨table,applied⟩ := DriverStartupApplied.table range opened lo hi types
  refine ⟨d,table,applied,(DriverWrittenWords.resolver_iff ok fun e mem =>
    (d.each e mem).1).mpr ?_⟩
  intro e mem
  obtain ⟨_,zero,_,_,write⟩ := d.each e mem
  exact ⟨write,.inl zero⟩

#print axioms decode
#print axioms contents
end SystemLink.Meaning.DriverStartupWords
