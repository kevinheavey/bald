import DriverFrameReaderSources
import DriverFrameReaderMir
import DriverFrameChoice

/-! Reader end of the ordinary GNU frame decision. A borrowed row need
not be live, allocated or unmasked. No claim about storage after delivery. -/
namespace DriverFrameReader
open DriverFrameChoice SystemLink SystemLink.Meaning LinkReference LinkReference.Equivalence DriverGnuDomain

attribute [local irreducible] Relr.Elf.number Short.byte

def slice (b : ByteArray) (start n : Nat) : Bytes :=
  (List.range n).map fun j => Short.byte b (start+j)

private theorem first_zero (b : ByteArray) (n p : Nat) :
    (slice b p n).takeWhile (· != 0) = Short.textIn b n p := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    have cons : slice b p (n+1) = Short.byte b p :: slice b (p+1) n := by
      unfold slice
      rw [List.range_succ_eq_map]
      simp only [List.map_cons,List.map_map,Function.comp_def,Nat.add_zero]
      simp only [Nat.add_assoc,Nat.add_comm 1]
    rw [cons,Short.textIn,List.takeWhile_cons]
    by_cases zero : Short.byte b p = 0 <;> simp [zero,ih]

/-- The drop/map/takeWhile expression in BaldStage.text. Only the
table bytes and the header offset are needed, including for suffixes
shared by several names. -/
theorem table_text {α : Type} {table : List α} {value : α → Nat} {b : ByteArray}
    (whole : table.map value = slice b (names b) (limit b))
    {i start : Nat} (label : start = offset b i) :
    ((table.drop start).map value).takeWhile (· != 0) = scan b i := by
  have tail : (table.drop start).map value =
      slice b (names b + start) (limit b - start) := by
    rw [List.map_drop,whole]
    apply List.ext_getElem
    · simp [slice]
    · intro j _ _
      simp [slice,Nat.add_assoc]
  rw [tail,first_zero,label]
  rfl

def fromTable (table : Bytes) (start base i : Nat) (cache : List Nat) : Bytes :=
  let tail := table.drop start
  lookup start table.length (slot base (base + 64*i) cache) tail.take
    (tail.takeWhile (· != 0))

theorem fromTable_eq {table : Bytes} {b : ByteArray} {i start base : Nat} {cache : List Nat}
    (whole : table = slice b (names b) (limit b)) (label : start = offset b i)
    (room : base + 64*i < 2^64) (measured : Measured cache i (scan b i).length) :
    fromTable table start base i cache = scan b i := by
  have cold : (table.drop start).takeWhile (· != 0) = scan b i := by
    simpa using table_text (table := table) (value := id) (by simpa using whole) label
  unfold fromTable
  rw [← cold] at measured ⊢
  exact lookup_eq room measured (List.prefix_iff_eq_take.mp (List.takeWhile_prefix _)).symm

/-- Read the header at its ELF64 coordinate. The pointer into the
possibly repaired array is independent of the on-disk offset. -/
def sectionName (b : ByteArray) (base i : Nat) (cache : List Nat) (field : Nat) : Bytes :=
  let entry := slot base (base + 64*i) cache
  let start := if entry.isSome then Relr.Elf.number b (pos b i + 4*field) 4 else offset b i
  fromTable (slice b (names b) (limit b)) start base i cache

theorem name_eq {file : ObjectFile} (coords : Coordinates file)
    {i base : Nat} (lt : i < file.sections.size)
    (nz : file.sections[i]!.kind ≠ 0)
    (room : base + 64*i < 2^64) {cache : List Nat}
    (measured : Measured cache i (scan file.bytes i).length) :
    sectionName file.bytes base i cache 0 = CoreLink.letters file.sections[i]!.name := by
  simp only [sectionName,Nat.mul_zero,Nat.add_zero,offset,ite_self]
  exact (fromTable_eq (b := file.bytes) rfl rfl room measured).trans
    ((coords.rows i lt).2.2 nz).2

private theorem scan_length (b : ByteArray) (n p : Nat) :
    (Short.textIn b n p).length ≤ n := by
  induction n generalizing p with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [Short.textIn]
    split
    · exact Nat.zero_le _
    · exact Nat.succ_le_succ (ih _)

/-- For every named row both the compact length encoding and checked_add
fit. The result is inside the actual table, even if the file continues. -/
theorem eager_bounds {file : ObjectFile} (coords : Coordinates file)
    {i : Nat} (lt : i < file.sections.size) (nz : file.sections[i]!.kind ≠ 0) :
    let b := file.bytes
    (scan b i).length+1 < 2^32 ∧ offset b i + (scan b i).length < 2^64 ∧
      offset b i + (scan b i).length ≤ limit b := by
  have table := coords.strings
  have small := coords.small
  have begins := ((coords.rows i lt).2.2 nz).1
  dsimp only [scan]
  have len := scan_length file.bytes (limit file.bytes - offset file.bytes i)
    (names file.bytes + offset file.bytes i)
  omega

/-- Cache construction from the bounded scan. A prefix may be missing
its tail and the choice of lazy rows is arbitrary. -/
def lengths (b : ByteArray) (count : Nat) (lazyRow : Nat → Bool) : List Nat :=
  (List.range count).map fun i => if lazyRow i then 0 else (scan b i).length+1

theorem lengths_measured (b : ByteArray) (count i : Nat) (lazyRow : Nat → Bool) :
    Measured (lengths b count lazyRow) i (scan b i).length := by
  intro v h
  by_cases lt : i < count
  · simp only [lengths,List.getElem?_map,List.getElem?_range lt,Option.map_some,Option.some.injEq] at h
    subst v
    split <;> simp
  · have short : (lengths b count lazyRow).length ≤ i := by simp [lengths]; omega
    rw [List.getElem?_eq_none short] at h
    cases h

def readChoice (b : ByteArray) (base i : Nat) (cache : List Nat)
    (field : Nat) (p : Mir.Path) (edges : Mir.Fork) (g : Guards) : Option Choice :=
  Mir.classifyAt p edges {g with named := kind b i != 0 && g.named}
    (sectionName b base i cache field)

/-- Both callers use the same header and name. On SHT_NULL no equality
between the two name scans is needed, since the named guard is false. -/
theorem decisions {r : Resolved} (dir : Directory r)
    {f i : Nat} (place : Live.Place r f i) (coords : Coordinates r.files[f]!)
    {base : Nat} (room : base + 64*i < 2^64) {cache : List Nat}
    (measured : Measured cache i (scan r.files[f]!.bytes i).length)
    {p text edges} (checked : Mir.caller p text = some edges)
    (g : Nat → Guards) :
    readChoice r.files[f]!.bytes base i cache 0 p edges (g i) = some (choose r f g i) ∧
      choose r f g i ≠ .unwind := by
  obtain ⟨step,absent⟩ := DriverFrameChoice.decisions checked dir place g
  refine ⟨?_,absent⟩
  unfold readChoice
  rw [← (coords.rows i place.2).2.1]
  by_cases null : r.files[f]!.sections[i]!.kind = 0
  · simp [Mir.classifyAt,null,choose,guards,Live.at',classify]
  rw [name_eq coords place.2 null room measured]
  exact step

theorem direct {disk args selection} (ask : AsksSystemFor inv disk args selection)
    (files : ∀ file ∈ selection.link.source.files,
      Direct disk file.path ∧ disk.read file.path = some file.bytes)
    {f i : Nat} (place : Live.Place selection.link.source f i)
    {base : Nat} (room : base + 64*i < 2^64)
    (count : Nat) (lazyRow : Nat → Bool)
    {p text edges} (checked : Mir.caller p text = some edges)
    {obj strings packed : String} {field : Nat} (reader : ReaderMir.checked obj strings packed = some field)
    (g : Nat → Guards) :
    let r := selection.link.source
    let b := r.files[f]!.bytes
    Coordinates r.files[f]! ∧
      readChoice b base i (lengths b count lazyRow) field p edges (g i) = some (choose r f g i) ∧
      choose r f g i ≠ .unwind := by
  have mem : selection.link.source.files[f]! ∈ selection.link.source.files := by
    rw [getElem!_pos selection.link.source.files f place.1]
    exact Array.getElem_mem _
  obtain ⟨reg,_,_,read,same⟩ := source ask files _ mem
  have coords := coordinates reg read same
  rw [ReaderMir.field_zero reader]
  exact ⟨coords,decisions (DriverFrameChoice.directory ask files) place coords room
    (lengths_measured _ count i lazyRow) checked g⟩

#print axioms table_text
#print axioms fromTable_eq
#print axioms eager_bounds
#print axioms name_eq
#print axioms decisions
#print axioms direct
end DriverFrameReader
