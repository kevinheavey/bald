import SystemLinkMachine
import DynHash

/-! What a loader finds in the hash tables of a finished file, for every size
of address. The tables and the walk through a bucket are those of `DynHash`.
Only the filter in front of a GNU table depends on the size of an address. -/
namespace SystemLink.Hash
open Relr Relr.Elf Relr.Mapping Relr.Dynamic

structure Index where
  /-- The filter of this table lets every name pass. -/
  table : Dynamic.HashIndex.Table
  /-- Bits in a word of the filter. -/
  bits : Nat := 64
  /-- Empty for a table of the older kind. -/
  filter : Array Nat := #[]
  shift : Nat := 0

namespace Index
variable (x : Index)

/-- Whether the filter lets a name pass. -/
def passes (name : List Nat) : Bool :=
  x.filter.isEmpty ||
    let h := HashIndex.gnuHash name
    let word := x.filter.getD (h/x.bits % x.filter.size) 0
    word.testBit (h%x.bits) && word.testBit ((h >>> x.shift)%x.bits)

/-- The rows that a loader finds for a name. -/
def candidates (names : List (List Nat)) (exports : List Nat) (name : List Nat) : List Nat :=
  if x.passes name then x.table.candidates names exports name else []

def valid (names : List (List Nat)) (exports : List Nat) : Bool :=
  x.table.valid names exports && exports.all fun i => (names[i]?).any x.passes

/-- A valid table finds exactly the exported rows with that name. -/
theorem exact {x : Index} {names : List (List Nat)} {exports : List Nat} (ok : x.valid names exports = true)
    (name : List Nat) (i : Nat) : i ∈ x.candidates names exports name ↔ i ∈ exports ∧ names[i]? = some name := by
  obtain ⟨table,filter⟩ := (Bool.and_eq_true _ _).mp ok
  unfold candidates
  split
  · exact HashIndex.candidates_exact table name i
  · next no =>
    refine ⟨fun h => absurd h (by simp),fun ⟨mem,eq⟩ => ?_⟩
    have := List.all_eq_true.mp filter i mem
    rw [eq] at this
    exact absurd (by simpa using this) no

end Index

private def words (m : Machine) (b : ByteArray) (off n width : Nat) : Array Nat :=
  (Array.range n).map fun i => m.read b (off+width*i) width

private def mapped (b : ByteArray) (ss : List Segment) (p n : Nat) : Result Nat :=
  match mapRange ss b.size p n with
  | some off => .ok off
  | none => .error "unmapped hash table"

def readSysv (m : Machine) (b : ByteArray) (ss : List Segment) (p : Nat) : Result Index := do
  let w := m.hashWord
  let h ← mapped b ss p (2*w)
  let (buckets,count) := (m.read b h w,m.read b (h+w) w)
  require (buckets > 0 && count > 0) "invalid hash dimensions"
  let off ← mapped b ss p (w*(2+buckets+count))
  let base := off+w*(2+buckets)
  require (m.read b base w == 0) "invalid hash null chain"
  return {table := ⟨.sysv,words m b (off+2*w) buckets w,1,words m b (base+w) (count-1) w⟩}

/-- The table does not say how many rows there are. -/
def readGnu (m : Machine) (b : ByteArray) (ss : List Segment) (p count : Nat) : Result Index := do
  let h ← mapped b ss p 16
  let u := fun i => m.read b (h+4*i) 4
  let (buckets,first,size,shift) := (u 0,u 1,u 2,u 3)
  require (buckets > 0 && first > 0 && first ≤ count && size > 0 && size &&& (size-1) == 0 && shift < 32) "invalid GNU hash dimensions"
  let start := 16+m.word*size+4*buckets
  let off ← mapped b ss p start
  let heads := words m b (off+start-4*buckets) buckets 4
  let make := fun (first : Nat) (chains : Array Nat) =>
    ({table := ⟨.gnu #[2^64-1] 0,heads,first,chains⟩, bits := 8*m.word, filter := words m b (off+16) size m.word, shift} : Index)
  if heads.all (· == 0) then return make count #[]
  let base ← mapped b ss p (start+4*(count-first))
  return make first (words m b (base+start) (count-first) 4)

/-- The number of rows in `.dynsym`, from its section header. It has to be
the table that the loader uses, with the same names. -/
def rows (m : Machine) (b : ByteArray) (ts : Tags) : Result Nat := do
  let f := m.format
  let start := f.sections b
  let all := (Array.range (f.sectionCount b)).map fun i => (i,f.readSection b i (start+f.section_*i))
  let #[(i,s)] := all.filter (·.2.kind == 11) | throw "expected one dynamic symbol table"
  let some (j,strings) := all[s.link]? | throw "missing dynamic symbol names"
  let addr := fun i => f.address b (start+f.section_*i+8+f.word)
  require (s.stride == f.symbol && s.size % f.symbol == 0 && ts.lookup 11 == some f.symbol && ts.lookup 6 == some (addr i) &&
    strings.kind == 3 && ts.lookup 5 == some (addr j) && ts.lookup 10 == some strings.size) "invalid dynamic symbol table"
  return s.size/f.symbol

/-- The hash tables that the dynamic tags name, with the number of rows. -/
def read (m : Machine) (b : ByteArray) (ss : List Segment) (ts : Tags) : Result (Nat × List Index) := do
  let n ← rows m b ts
  let sysv ← match ts.lookup 4 with
    | none => pure []
    | some p =>
      let x ← readSysv m b ss p
      require (x.table.limit == n) "a hash table covers another number of symbols"
      pure [x]
  let gnu ← match ts.lookup 0x6ffffef5 with
    | none => pure []
    | some p => (fun x => [x]) <$> readGnu m b ss p n
  return (n,sysv ++ gnu)

def check (m : Machine) (b : ByteArray) (ss : List Segment) (ts : Tags) (names : List (List Nat)) (exports : List Nat) : Bool :=
  match read m b ss ts with
  | .error _ => false
  | .ok (n,xs) => n == names.length && !xs.isEmpty && xs.all (·.valid names exports)

theorem check_exact {m : Machine} {b : ByteArray} {ss : List Segment} {ts : Tags} {names : List (List Nat)} {exports : List Nat}
    (ok : check m b ss ts names exports = true) : ∃ xs, read m b ss ts = .ok (names.length,xs) ∧ xs ≠ [] ∧
      ∀ x ∈ xs, ∀ name i, i ∈ x.candidates names exports name ↔ i ∈ exports ∧ names[i]? = some name := by
  unfold check at ok
  split at ok
  · cases ok
  · next n xs eq =>
    simp only [Bool.and_eq_true,beq_iff_eq,List.all_eq_true,Bool.not_eq_true',List.isEmpty_eq_false_iff] at ok
    exact ⟨xs,by rw [eq,ok.1.1],ok.1.2,fun x hx => Index.exact (ok.2 x hx)⟩

end SystemLink.Hash
