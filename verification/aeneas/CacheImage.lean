import LeFields

/-! The file of a relink cache: what its bytes stand for, and which of them a checksum covers.

`Holds d h` says that the bytes `d` store the header `h`, and `Row d i r` that entry `i` is `r`. The writer has to
establish them and the reader may answer only with values for which they hold. So a cache reads back as it was
written, and the reader's answer for any other bytes is about those bytes.

A checksum has 32 bits. Different bytes can have the same one, so no theorem can say that every damage is found.
`Unforged` in `CacheClaims` names what is assumed instead. -/
open Aeneas Aeneas.Std
namespace CacheImage

abbrev Bytes := List Std.U8

/-- `n` bytes from `a` on, and the number that they store. -/
def part (d : Bytes) (a n : Nat) : Bytes := Stub.field d a n
def num (d : Bytes) (a n : Nat) : Nat := Stub.unsigned (part d a n)

theorem part_length (d : Bytes) (a n : Nat) (h : a + n ≤ d.length) : (part d a n).length = n := by
  simp only [part,Stub.field,List.length_take,List.length_drop]; omega

/-- Bytes in a row are equal if all of a longer part is. -/
theorem part_part (d : Bytes) (a n b m : Nat) (h : b + m ≤ n) : part (part d a n) b m = part d (a + b) m := by
  unfold part Stub.field
  rw [List.drop_take,List.take_take,List.drop_drop,Nat.min_eq_left (by omega)]

theorem part_of {d e : Bytes} {a n b m : Nat} (same : part d a n = part e a n) (lo : a ≤ b) (hi : b + m ≤ a + n) :
    part d b m = part e b m := by
  have : part (part d a n) (b - a) m = part (part e a n) (b - a) m := by rw [same]
  rwa [part_part _ _ _ _ _ (by omega),part_part _ _ _ _ _ (by omega),show a + (b - a) = b by omega] at this

theorem part_join (d : Bytes) (a n m : Nat) : part d a n ++ part d (a + n) m = part d a (n + m) := by
  simp only [part,Stub.field]; rw [← List.drop_drop,← List.take_add]
theorem part_all (d : Bytes) (n : Nat) (h : d.length = n) : part d 0 n = d := by
  simp only [part,Stub.field,List.drop_zero]; exact List.take_of_length_le (by omega)

/-! ### Places -/

def headerLength : Nat := 248
/-- The keys of the name hash: 1,026 words. -/
def keysLength : Nat := 8208
def entriesAt : Nat := headerLength + keysLength
def entryLength : Nat := 152
def entryAt (i : Nat) : Nat := entriesAt + i * entryLength
/-- The bytes of entry `i`. -/
def slot (d : Bytes) (i : Nat) : Bytes := part d (entryAt i) entryLength
def keys (d : Bytes) : Bytes := part d headerLength keysLength

/-- A digest of the output: where a build ID was hashed as zeros, and 20 bytes. -/
structure Digest where
  zeroed : Option Nat
  bytes : Bytes

/-- What the header says about the link before. -/
structure Header where
  /-- The recording, and the state of its code repairs. -/
  generation : Bytes
  root : Bytes
  /-- The revision of the replacement state, 0 if there is none. -/
  state : Nat
  count : Nat
  /-- The hashes of the command. Zero says that there is none. -/
  strict : Nat
  rename : Nat
  churn : Nat
  /-- The output: size, mtime, ctime, inode, device and digest. -/
  output : List Nat
  digest : Option Digest
  notesAt : Nat
  notesLength : Nat
  idAt : Nat
  idLength : Nat
  idKind : Nat
  incremental : Bool
  recent : Bool
  sizes : Bool

/-- The 40 bytes of a digest. Everything that it does not use is zero. -/
def DigestAt (b : Bytes) : Option Digest → Prop
  | none => b = List.replicate 40 0#u8
  | some g => part b 0 1 = [if g.zeroed.isSome then 2#u8 else 1#u8] ∧ part b 1 7 = List.replicate 7 0#u8 ∧
      num b 8 8 = g.zeroed.getD 0 ∧ part b 16 20 = g.bytes ∧ part b 36 4 = List.replicate 4 0#u8

/-- A flag: zero, or any other byte. -/
def flag (d : Bytes) (a : Nat) : Bool := num d a 1 ≠ 0

/-- `d` stores the header `h`. The rest is about any image: its length, the version of the format, and the program
that wrote it. -/
structure Holds (d : Bytes) (h : Header) : Prop where
  generation : part d 44 16 = h.generation
  root : part d 200 16 = h.root
  state : num d 216 16 = h.state
  inverse : num d 232 16 = 2 ^ 128 - 1 - h.state
  count : num d 16 8 = h.count
  strict : num d 32 8 = h.strict
  rename : num d 112 8 = h.rename
  churn : num d 64 8 = h.churn
  output : (List.range 5).map (fun k => num d (120 + 8 * k) 8) = h.output
  digest : DigestAt (part d 160 40) h.digest
  notesAt : num d 72 8 = h.notesAt
  notesLength : num d 80 8 = h.notesLength
  idAt : num d 88 8 = h.idAt
  idLength : num d 96 4 = h.idLength
  idKind : num d 100 1 = h.idKind
  incremental : flag d 101 = h.incremental
  recent : flag d 102 = h.recent
  sizes : flag d 103 = h.sizes

/-- The magic number, `BALDHCG` and a zero. -/
def magic : Bytes := [0x42#u8,0x41#u8,0x4c#u8,0x44#u8,0x48#u8,0x43#u8,0x47#u8,0x00#u8]

/-- This program can read the format: a cache of another version or another program is not one. `exe` identifies the
running program, and `symbol` is the size of the record that it keeps for a global symbol. -/
structure Ours (exe symbol : Nat) (d : Bytes) (length : Nat) : Prop where
  magic : part d 0 8 = magic
  entry : num d 8 4 = entryLength
  symbol : num d 12 4 = symbol
  length : num d 24 8 = length
  known : exe ≠ 0
  exe : num d 104 8 = exe

/-! ### Entries -/

/-- A table of an entry: its place, and its length in elements. -/
structure Table where
  at_ : Nat
  count : Nat

/-- An input file. -/
structure Entry where
  path : Table
  stamp : Nat
  size : Nat
  mtime : Nat
  symbols : Nat
  first : Nat
  strings : Nat
  hash : Nat
  names : Table
  signatures : Table
  lengths : Table
  reach : Table
  merged : Table
  patch : Table

/-- The 152 bytes `b` are the entry `r`. -/
structure Row (b : Bytes) (r : Entry) : Prop where
  path : (⟨num b 0 8,num b 8 4⟩ : Table) = r.path
  stamp : num b 12 4 = r.stamp
  size : num b 16 8 = r.size
  mtime : num b 24 8 = r.mtime
  symbols : num b 32 4 = r.symbols
  first : num b 36 4 = r.first
  strings : num b 40 4 = r.strings
  names : (⟨num b 48 8,num b 64 4⟩ : Table) = r.names
  hash : num b 56 8 = r.hash
  signatures : (⟨num b 72 8,num b 80 4⟩ : Table) = r.signatures
  lengths : (⟨num b 88 8,num b 96 4⟩ : Table) = r.lengths
  reach : (⟨num b 104 8,num b 112 4⟩ : Table) = r.reach
  merged : (⟨num b 120 8,num b 128 4⟩ : Table) = r.merged
  patch : (⟨num b 136 8,num b 144 4⟩ : Table) = r.patch

theorem row_unique {b : Bytes} {r s : Entry} (x : Row b r) (y : Row b s) : r = s := by
  cases r; cases s
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14⟩ := x
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14⟩ := y
  simp only at *
  subst_vars; rfl

/-! ### Checksums -/

/-- Checksums of regions. `Checksum` gives 32 bits for any bytes; nothing is assumed about it. -/
abbrev Checksum := Bytes → BitVec 32

/-- The fields of the header that no link rewrites, and the keys of the name hash. The hashes of the command, the
output, the generation, the repair state and the hint about recent relinks are left out: a relink changes them in place. -/
def fixed (d : Bytes) : List Bytes := [part d 0 32,part d 64 38,part d 103 9,part d headerLength keysLength]
def headerCheck (hash : Checksum) (d : Bytes) : BitVec 32 :=
  (fixed d).foldl (fun c p => c.rotateLeft 7 ^^^ hash p) 0x91e10da5#32

/-- The bytes with zeros in `n` places from `a` on. -/
def blank (b : Bytes) (a n : Nat) : Bytes := b.take a ++ List.replicate n 0#u8 ++ b.drop (a + n)

theorem blank_length (b : Bytes) (a n : Nat) (h : a + n ≤ b.length) : (blank b a n).length = b.length := by
  simp only [blank,List.length_append,List.length_take,List.length_replicate,List.length_drop]; omega

theorem blank_get (b : Bytes) (a n i : Nat) (h : a + n ≤ b.length) : (blank b a n)[i]? = if a ≤ i ∧ i < a + n then some 0#u8 else b[i]? := by
  unfold blank
  by_cases lo : i < a
  · rw [ite_eq_right (by omega),List.append_assoc,List.getElem?_append_left (by simp; omega),List.getElem?_take_of_lt lo]
  · by_cases hi : i < a + n
    · rw [ite_eq_left (by omega),List.append_assoc,List.getElem?_append_right (by simp; omega),
        List.getElem?_append_left (by simp; omega),List.getElem?_replicate_of_lt (by simp; omega)]
    · rw [ite_eq_right (by omega),List.getElem?_append_right (by simp; omega),List.getElem?_drop]
      congr 1; simp; omega

theorem part_blank (b : Bytes) (a n k m : Nat) (h : a + n ≤ b.length) (apart : k + m ≤ a ∨ a + n ≤ k) :
    part (blank b a n) k m = part b k m := by
  apply List.ext_getElem?
  intro i
  simp only [part,Stub.field,List.getElem?_take,List.getElem?_drop,blank_get b a n _ h]
  split_ifs with x y <;> first | rfl | omega

/-- An entry without its stamp, its mtime and the two checksums that are stored after it. -/
def masked (b : Bytes) : Bytes := blank (blank (blank (blank b 12 4) 24 8) 44 4) 84 4

/-- The mask leaves the other fields. -/
theorem part_masked (b : Bytes) (k m : Nat) (h : b.length = 152) (apart : (k + m ≤ 12 ∨ 16 ≤ k) ∧ (k + m ≤ 24 ∨ 32 ≤ k) ∧
    (k + m ≤ 44 ∨ 48 ≤ k) ∧ (k + m ≤ 84 ∨ 88 ≤ k)) : part (masked b) k m = part b k m := by
  have l1 := blank_length b 12 4 (by omega)
  have l2 := blank_length (blank b 12 4) 24 8 (by omega)
  have l3 := blank_length (blank (blank b 12 4) 24 8) 44 4 (by omega)
  unfold masked
  rw [part_blank _ _ _ _ _ (by omega) (by omega),part_blank _ _ _ _ _ (by omega) (by omega),part_blank _ _ _ _ _ (by omega) (by omega),
    part_blank _ _ _ _ _ (by omega) (by omega)]

def keyCheck (hash : Checksum) (b path : Bytes) : BitVec 32 := hash path ^^^ hash (masked b)

def chain (hash : Checksum) (seed : BitVec 32) (tables : List Bytes) : BitVec 32 :=
  tables.foldl (fun c t => c.rotateLeft 5 ^^^ hash t) seed
/-- The tables of symbols and section lengths, which a re-placing patch reads. -/
def namesCheck (hash : Checksum) (names : List Bytes) : BitVec 32 := chain hash 0#32 names
/-- All tables that were computed from an input, and the keys that they were computed with. -/
def tableCheck (hash : Checksum) (keys : Bytes) (names rest : List Bytes) : BitVec 32 :=
  chain hash (namesCheck hash names ^^^ hash keys) rest

end CacheImage
