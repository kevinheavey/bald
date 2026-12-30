import DynHashBound

/-! Dynamic name lookup. Both ELF hash formats can return several rows
for one name. Versions and visibility distinguish the candidate rows. -/
namespace Relr.Dynamic

open Mapping Elf

namespace HashIndex

def sysvHash (name : NameBytes) : Nat :=
  name.foldl (fun h c =>
    let v := (16*h+c) % 2^32
    (v % 2^28) ^^^ (16*(v / 2^28))) 0

def gnuHash (name : NameBytes) : Nat :=
  name.foldl (fun h c => (33*h+c) % 2^32) 5381

/-- The same with machine words. Lean's compiler reads the number 2^32 from a string at each use. -/
private def sysvWords (name : NameBytes) : Nat :=
  (name.foldl (fun h c =>
    let v := 16*h+UInt32.ofNat c
    (v % 0x10000000) ^^^ (16*(v / 0x10000000))) (0 : UInt32)).toNat

@[csimp] theorem sysvHash_words : sysvHash = sysvWords := by
  funext name
  have each : ∀ h : UInt32, name.foldl (fun h c =>
      let v := (16*h+c) % 2^32
      (v % 2^28) ^^^ (16*(v / 2^28))) h.toNat = (name.foldl (fun h c =>
      let v := 16*h+UInt32.ofNat c
      (v % 0x10000000) ^^^ (16*(v / 0x10000000))) h).toNat := by
    induction name with
    | nil => intro h; rfl
    | cons c name ih =>
      intro h
      simp only [List.foldl_cons]
      rw [← ih]
      congr 1
      simp only [UInt32.toNat_xor,UInt32.toNat_mod,UInt32.toNat_mul,UInt32.toNat_div,UInt32.toNat_add,UInt32.toNat_ofNat',UInt32.reduceToNat]
      have small : 16*((16*h.toNat+c) % 2^32/2^28) < 2^32 := by omega
      simp only [Nat.mod_add_mod,Nat.add_mod_mod]
      rw [Nat.mod_eq_of_lt small]
  exact each 0

private def gnuWords (name : NameBytes) : Nat :=
  (name.foldl (fun h c => 33*h+UInt32.ofNat c) (5381 : UInt32)).toNat

@[csimp] theorem gnuHash_words : gnuHash = gnuWords := by
  funext name
  have each : ∀ h : UInt32, name.foldl (fun h c => (33*h+c) % 2^32) h.toNat =
      (name.foldl (fun h c => 33*h+UInt32.ofNat c) h).toNat := by
    induction name with
    | nil => intro h; rfl
    | cons c name ih => intro h; simp only [List.foldl_cons]; rw [← ih]; simp
  exact each 5381

inductive Format where
  | sysv
  | gnu (bloom : Array Nat) (shift : Nat)
  deriving Repr

structure Table where
  format : Format
  heads : Array Nat
  first : Nat
  chains : Array Nat
  deriving Repr

def Table.limit (t : Table) := t.first + t.chains.size

private def mappedAt (b : ByteArray) (ss : List Segment) (p n : Nat) : Except String Nat := do
  let some off := mapRange ss b.size p n | throw "unmapped hash table"
  return off

private def words (b : ByteArray) (off n width : Nat) : Array Nat :=
  ((List.range n).map fun i => number b (off + width*i) width).toArray

def readSysv (b : ByteArray) (ss : List Segment) (p : Nat) : Except String Table := do
  let h ← mappedAt b ss p 8
  let buckets := number b h 4
  let count := number b (h+4) 4
  need (buckets > 0 && count > 0) "invalid SysV hash dimensions"
  let off ← mappedAt b ss p (8+4*(buckets+count))
  let base := off+8+4*buckets
  need (number b base 4 == 0) "invalid SysV hash null chain"
  return ⟨.sysv, words b (off+8) buckets 4, 1, words b (base+4) (count-1) 4⟩

/-- GNU hash has no count field. A chain terminator cannot establish the
extent of the symbol table it is supposed to index. Use the independent
count even for an empty suffix with trailing undefined symbols. -/
def readGnu (b : ByteArray) (ss : List Segment) (p count : Nat) :
    Except String Table := do
  let h ← mappedAt b ss p 16
  let buckets := number b h 4
  let first := number b (h+4) 4
  let size := number b (h+8) 4
  let shift := number b (h+12) 4
  need (buckets > 0 && first > 0 && first ≤ count && size > 0 &&
    size &&& (size-1) == 0 && shift < 32) "invalid GNU hash dimensions"
  let headerSize := gnuPrefixSize size buckets
  let off ← mappedAt b ss p headerSize
  let bloom := words b (off+16) size 8
  let heads := words b (off+16+8*size) buckets 4
  if heads.all (· == 0) then
    -- GNU ld can use symoffset=1 with several imports and no exports.
    -- Table.valid also requires all exported indices to be in the suffix.
    return ⟨.gnu bloom shift, heads, count, #[]⟩
  let length := count-first
  let base ← mappedAt b ss p (headerSize+4*length)
  return ⟨.gnu bloom shift, heads, first, words b (base+headerSize) length 4⟩

/-- Low-level entry for a caller which already has an independent count. -/
def decodeCounted (b : ByteArray) (ss : List Segment) (ts : Tags) (n : Nat) :
    Except String (List Table) := do
  need (n > 0 && 24*n ≤ b.size) "dynamic symbol count exceeds image"
  let mut tables := []
  if let some p := ts.lookup 4 then
    let t ← readSysv b ss p
    need (t.limit == n) "SysV hash disagrees with SHT_DYNSYM"
    tables := [t]
  if let some p := ts.lookup 0x6ffffef5 then
    let t ← readGnu b ss p n
    tables := tables ++ [t]
  need (!tables.isEmpty) "missing dynamic hash table"
  return tables

/-- ELF64 e_shnum uses zero as the escape for the count stored
in sh_size of section zero. A missing section table still fails. -/
def headerCount (b : ByteArray) : Nat :=
  if number b 60 2 = 0 then number b (number b 40 8 + 32) 8 else number b 60 2

def dynSections (b : ByteArray) : List Nat :=
  let start := number b 40 8
  (List.range (headerCount b)).filterMap fun i =>
    let p := start + 64*i
    if number b (p+4) 4 == 11 then some p else none

/-- The unique allocated SHT_DYNSYM must match DT_SYMTAB at both its
virtual address and its physical offset. Its sh_link must describe the
same string table that the symbol name reader uses. -/
def extentOK (b : ByteArray) (ss : List Segment) (ts : Tags) (p n : Nat) : Bool :=
  let start := number b 40 8
  let count := headerCount b
  let idx := number b (p+40) 4
  let q := start + 64*idx
  let addr := number b (p+16) 8
  let str := number b (q+16) 8
  let len := number b (q+32) 8
  decide (dynSections b = [p] ∧ start+64 ≤ p ∧ p+64 ≤ start+64*count ∧
    number b (p+4) 4 = 11 ∧ number b (p+8) 8 = 2 ∧ number b (p+56) 8 = 24 ∧
    0 < n ∧ number b (p+32) 8 = 24*n ∧ ts.lookup 6 = some addr ∧
    ts.lookup 11 = some 24 ∧ mapRange ss b.size addr (24*n) = some (number b (p+24) 8) ∧
    0 < idx ∧ idx < count ∧ number b (q+4) 4 = 3 ∧
    ts.lookup 5 = some str ∧ ts.lookup 10 = some len ∧
    mapRange ss b.size str len = some (number b (q+24) 8))

def sectionCount (b : ByteArray) (ss : List Segment) (ts : Tags) : Except String Nat := do
  let start := number b 40 8
  let count := headerCount b
  need (b.size ≥ 64 && start ≥ 64 && number b 58 2 == 64 && start+64*count ≤ b.size)
    "invalid section header table"
  need (0 < count && number b (start+4) 4 == 0) "invalid null section header"
  let [p] := dynSections b | throw "expected unique SHT_DYNSYM"
  let n := number b (p+32) 8 / 24
  need (extentOK b ss ts p n) "invalid SHT_DYNSYM extent or link"
  return n

/-- Prefer an explicit count. Only genuinely sectionless GNU-only
files can use an adjacent lookup table to establish the extent. -/
@[irreducible] private def symbolCount (b : ByteArray) (ss : List Segment) (ts : Tags) : Except String Nat := do
  if number b 40 8 = 0 then
    need (b.size ≥ 64 && number b 60 2 == 0 && number b 62 2 == 0 &&
      (number b 58 2 == 0 || number b 58 2 == 64)) "inconsistent sectionless header"
    let some p := ts.lookup 4 | return (← adjacentCount b ss ts).val
    let some off := mapRange ss b.size p 8 | throw "unmapped DT_HASH header"
    let n := number b (off+4) 4
    let some sym := ts.lookup 6 | throw "missing DT_SYMTAB"
    need (n > 0 && ts.lookup 11 == some 24 && (mapRange ss b.size sym (24*n)).isSome)
      "invalid sectionless symbol range"
    return n
  else sectionCount b ss ts

def decode (b : ByteArray) (ss : List Segment) (ts : Tags) :
    Except String (Nat × List Table) := do
  let n ← symbolCount b ss ts
  return (n, ← decodeCounted b ss ts n)

structure SectionExtent (b : ByteArray) (ss : List Segment) (ts : Tags) (n : Nat) : Prop where
  headers : number b 40 8 ≥ 64 ∧ number b 58 2 = 64 ∧
    number b 40 8 + 64*headerCount b ≤ b.size
  nullRow : 0 < headerCount b ∧ number b (number b 40 8 + 4) 4 = 0
  extended : number b 60 2 = 0 → headerCount b = number b (number b 40 8 + 32) 8
  sectionRow : ∃ p, dynSections b = [p] ∧ p+64 ≤ b.size ∧ number b (p+4) 4 = 11 ∧
    number b (p+56) 8 = 24 ∧ number b (p+32) 8 = 24*n ∧
    ts.lookup 6 = some (number b (p+16) 8) ∧
    mapRange ss b.size (number b (p+16) 8) (24*n) = some (number b (p+24) 8)

structure SysvExtent (b : ByteArray) (ss : List Segment) (ts : Tags) (n : Nat) : Prop where
  sectionless : number b 40 8 = 0 ∧ number b 60 2 = 0 ∧ number b 62 2 = 0
  nchain : ∃ p off, ts.lookup 4 = some p ∧ mapRange ss b.size p 8 = some off ∧
    number b (off+4) 4 = n
  rows : 0 < n ∧ ts.lookup 11 = some 24 ∧ ∃ sym, ts.lookup 6 = some sym ∧
    (mapRange ss b.size sym (24*n)).isSome

def Extent (b : ByteArray) (ss : List Segment) (ts : Tags) (n : Nat) :=
  SectionExtent b ss ts n ∨ SysvExtent b ss ts n ∨ GnuExtent b ss ts n

private theorem passed {α : Type} {cond : Bool} {msg : String}
    {k : Unit → Except String α} {x : α}
    (h : (need cond msg >>= k) = .ok x) : cond ∧ k () = .ok x := by
  cases cond
  · cases h
  · exact ⟨rfl,h⟩

private theorem bound {α β : Type} {p : Except String α} {k : α → Except String β} {x : β}
    (h : (p >>= k) = .ok x) : ∃ y, p = .ok y ∧ k y = .ok x := by
  cases p with
  | error => cases h
  | ok y => exact ⟨y,rfl,h⟩

/-- The selected table reads DT_GNU_HASH if present and DT_HASH otherwise. -/
theorem preferred {b : ByteArray} {ss : List Segment} {ts : Tags} {n : Nat}
    {tables : List Table} {t : Table} (ok : decode b ss ts = .ok (n,tables))
    (last : tables.getLast? = some t) :
    match ts.lookup 0x6ffffef5 with
    | some p => readGnu b ss p n = .ok t
    | none => ∃ p, ts.lookup 4 = some p ∧ readSysv b ss p = .ok t := by
  unfold decode at ok
  obtain ⟨count,_,rest⟩ := bound ok
  obtain ⟨xs,valid,done⟩ := bound rest
  cases done
  unfold decodeCounted at valid
  obtain ⟨_,rest⟩ := passed valid
  cases s : ts.lookup 4 with
  | none =>
    cases g : ts.lookup 0x6ffffef5 with
    | none =>
      simp only [s,g] at rest
      cases rest
    | some p =>
      simp only [s,g] at rest
      obtain ⟨gnu,h,step⟩ := bound (p := readGnu b ss p n) rest
      cases step
      simp at last
      exact last ▸ h
  | some q =>
    simp only [s] at rest
    obtain ⟨sys,h,step⟩ := bound rest
    obtain ⟨_,next⟩ := passed step
    cases g : ts.lookup 0x6ffffef5 with
    | none =>
      simp only [g] at next
      cases next
      simp at last
      exact ⟨q,rfl,last ▸ h⟩
    | some p =>
      simp only [g] at next
      obtain ⟨gnu,k,step⟩ := bound (p := readGnu b ss p n) next
      cases step
      simp at last
      exact last ▸ k

theorem count_exact {b : ByteArray} {ss : List Segment} {ts : Tags} {n : Nat}
    {tables : List Table} (ok : decode b ss ts = .ok (n,tables)) : Extent b ss ts n := by
  cases hn : symbolCount b ss ts with
  | error => simp [decode, hn, bind, Except.bind] at ok
  | ok count =>
    cases ht : decodeCounted b ss ts count with
    | error => simp [decode, hn, ht, bind, Except.bind] at ok
    | ok ts' =>
      simp only [decode, hn, ht, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at ok
      obtain ⟨rfl,rfl⟩ := ok
      unfold symbolCount at hn
      split at hn
      · rename_i absent
        obtain ⟨header,x⟩ := passed hn
        simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at header
        split at x
        case h_2 =>
          obtain ⟨z,_,done⟩ := bound (p := adjacentCount b ss ts) x
          cases done
          exact .inr (.inr ⟨⟨absent,header.1.1.2,header.1.2⟩,z.property⟩)
        rename_i p tag
        split at x <;> try cases x
        rename_i off mapped
        split at x <;> try cases x
        rename_i sym found
        obtain ⟨rows,h⟩ := passed x
        cases h
        simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at rows
        exact .inr (.inl ⟨⟨absent,header.1.1.2,header.1.2⟩,⟨p,off,tag,mapped,rfl⟩,
          rows.1.1,rows.1.2,sym,found,rows.2⟩)
      left
      unfold sectionCount at hn
      obtain ⟨range,rest⟩ := passed hn
      obtain ⟨nullRow,h⟩ := passed rest
      split at h <;> try cases h
      rename_i p _
      obtain ⟨good,finish⟩ := passed h
      cases finish
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at range nullRow
      simp only [extentOK,decide_eq_true_eq] at good
      obtain ⟨unique,_,endRow,kind,_,stride,_,size,addr,_,mapped,_⟩ := good
      exact ⟨⟨range.1.1.2,range.1.2,range.2⟩,nullRow,fun zero => by simp [headerCount,zero],
        p,unique,Nat.le_trans endRow range.2,kind,stride,size,addr,mapped⟩

/-- A walk either reaches the actual chain terminator or fails. Both
formats consume at most the number of chain entries in any valid walk. -/
def Table.walk (t : Table) : Nat → Nat → Option (List Nat)
  | _, 0 => some []
  | 0, _+1 => none
  | fuel+1, i+1 => do
    let row := i+1
    if row < t.first then none else
      let entry ← t.chains[row-t.first]?
      let next := match t.format with
        | .sysv => entry
        | .gnu _ _ => if entry % 2 == 1 then 0 else row+1
      return row :: (← t.walk fuel next)

def Table.path (t : Table) (j : Nat) : Option (List Nat) := do
  t.walk t.chains.size (← t.heads[j]?)

def Table.bucket (t : Table) (n : NameBytes) : Nat :=
  (match t.format with
    | .sysv => sysvHash n
    | .gnu _ _ => gnuHash n) % t.heads.size

def Table.bloomOK (t : Table) (n : NameBytes) : Bool :=
  match t.format with
  | .sysv => true
  | .gnu bloom shift =>
    let h := gnuHash n
    let bits := bloom.getD (h/64 % bloom.size) 0
    bits.testBit (h%64) && bits.testBit ((h >>> shift)%64)

def Table.fingerprint (t : Table) (n : NameBytes) (i : Nat) : Bool :=
  match t.format with
  | .sysv => true
  | .gnu _ _ => t.chains.getD (i-t.first) 0 / 2 == gnuHash n / 2

def Table.candidates (t : Table) (names : List NameBytes) (exports : List Nat) (n : NameBytes) :
    List Nat :=
  if t.bloomOK n then
    ((t.path (t.bucket n)).getD []).filter fun i =>
      t.fingerprint n i && decide (names[i]? = some n) && decide (i ∈ exports)
  else []

private def bucketOK (t : Table) (names : List NameBytes) (j : Nat) : Bool :=
  match t.path j with
  | none => false
  | some rows => rows.all fun i =>
    match names[i]? with
    | none => false
    | some n => t.bucket n == j && t.bloomOK n && t.fingerprint n i

/-- Validate every bucket and compare the combined walk with the
full hashed range. Missing, repeated and misplaced rows all fail. -/
def Table.valid (t : Table) (names : List NameBytes) (exports : List Nat) : Bool :=
  let buckets := List.range t.heads.size
  let seen := buckets.flatMap fun j => (t.path j).getD []
  buckets.all (bucketOK t names) &&
    decide (seen.mergeSort (fun i j => decide (i ≤ j)) = List.range' t.first t.chains.size) &&
    exports.all (fun i => decide (t.first ≤ i ∧ i < t.limit))

/-- The same with the names in an array. Finding each name in a list takes time that grows with the square of their number. -/
private def Table.validArray (t : Table) (names : List NameBytes) (exports : List Nat) : Bool :=
  let buckets := List.range t.heads.size
  let seen := buckets.flatMap fun j => (t.path j).getD []
  let named := names.toArray
  (buckets.all fun j => match t.path j with
    | none => false
    | some rows => rows.all fun i =>
      match named[i]? with
      | none => false
      | some n => t.bucket n == j && t.bloomOK n && t.fingerprint n i) &&
    decide (seen.mergeSort (fun i j => decide (i ≤ j)) = List.range' t.first t.chains.size) &&
    exports.all (fun i => decide (t.first ≤ i ∧ i < t.limit))

@[csimp] theorem Table.valid_array : @Table.valid = @Table.validArray := by
  funext t names exports
  simp only [Table.valid,Table.validArray,List.getElem?_toArray]
  rfl

end HashIndex

def hashCount (b : ByteArray) (ss : List Segment) (ts : Tags) : Except String Nat := do
  return (← HashIndex.decode b ss ts).1

def checkHashes (b : ByteArray) (ss : List Segment) (ts : Tags)
    (names : List NameBytes) (exports : List Nat) : Bool :=
  match HashIndex.decode b ss ts with
  | .error _ => false
  | .ok (count,tables) => count == names.length && !tables.isEmpty &&
      tables.all fun t => t.valid names exports

namespace HashIndex

/-- The combined bucket walks are a permutation of the full hashed
range, including symbols which need not be public definitions. -/
theorem walks {t : Table} {names : List NameBytes} {exports : List Nat}
    (ok : t.valid names exports) :
    ((List.range t.heads.size).flatMap fun j => (t.path j).getD []).Perm
      (List.range' t.first t.chains.size) := by
  have eq := of_decide_eq_true ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ok).1).2
  rw [← eq]
  exact (List.mergeSort_perm _ _).symm

private theorem bucket_sublist (paths : Nat → List Nat) (xs : List Nat) (j : Nat)
    (h : j ∈ xs) : (paths j).Sublist (xs.flatMap paths) := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.flatMap_cons]
    rcases List.mem_cons.mp h with rfl | tail
    · exact List.sublist_append_left _ _
    · exact (ih tail).trans (List.sublist_append_right _ _)

/-- Equal names can yield multiple distinct candidates, but no
dynamic symbol index is visited twice. -/
theorem candidates_nodup {t : Table} {names : List NameBytes} {exports : List Nat}
    (ok : t.valid names exports) (n : NameBytes) :
    (t.candidates names exports n).Nodup := by
  have unique := (walks ok).nodup_iff.mpr (List.nodup_range')
  unfold Table.candidates
  split
  · apply List.filter_sublist.nodup
    by_cases h : t.bucket n < t.heads.size
    · exact (bucket_sublist (fun j => (t.path j).getD []) (List.range t.heads.size)
        (t.bucket n) (List.mem_range.mpr h)).nodup unique
    · simp [Table.path, getElem?_neg t.heads (t.bucket n) h]
  · exact List.nodup_nil

/-- A successful validation witnesses a terminating walk from the
bucket computed for any row in the hashed range. -/
theorem reaches {t : Table} {names : List NameBytes} {exports : List Nat}
    (ok : t.valid names exports) (i : Nat) (lo : t.first ≤ i) (hi : i < t.limit) :
    ∃ n rows, names[i]? = some n ∧ t.bloomOK n ∧ t.fingerprint n i ∧
      t.path (t.bucket n) = some rows ∧ i ∈ rows := by
  have perm := walks ok
  simp only [Table.valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
  have covered : i ∈ List.range' t.first t.chains.size :=
    List.mem_range'.mpr ⟨i - t.first, by unfold Table.limit at hi; omega, by omega⟩
  obtain ⟨j, hj, found⟩ := List.mem_flatMap.mp (perm.mem_iff.mpr covered)
  have bucket := ok.1.1 j hj
  unfold bucketOK at bucket
  cases path : t.path j with
  | none => simp [path] at bucket
  | some rows =>
    simp only [path, List.all_eq_true] at bucket
    simp only [path, Option.getD_some] at found
    have row := bucket i found
    cases name : names[i]? with
    | none => simp [name] at row
    | some n =>
      simp only [name, Bool.and_eq_true, beq_iff_eq] at row
      exact ⟨n, rows, rfl, row.1.2, row.2, row.1.1.symm ▸ path, found⟩

/-- Exact candidate membership for every query, including absent names
and repeated names with different dynamic symbol indices. -/
theorem candidates_exact {t : Table} {names : List NameBytes} {exports : List Nat}
    (ok : t.valid names exports) (n : NameBytes) (i : Nat) :
    i ∈ t.candidates names exports n ↔ i ∈ exports ∧ names[i]? = some n := by
  constructor
  · intro h
    unfold Table.candidates at h
    split at h
    · simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨h.2.2,h.2.1.2⟩
    · contradiction
  · rintro ⟨ex, name⟩
    have range := of_decide_eq_true (List.all_eq_true.mp ((Bool.and_eq_true _ _).mp ok).2 i ex)
    obtain ⟨m,rows,eq,bloom,fp,path,mem⟩ := reaches ok i range.1 range.2
    cases Option.some.inj (eq.symm.trans name)
    simp [Table.candidates, bloom, path, mem, fp, name, ex]

/-- The last table is GNU whenever present. Within a table, retain
chain order by visiting each bucket consecutively. -/
def order (b : ByteArray) (ss : List Segment) (ts : Tags) : List Nat :=
  match decode b ss ts with
  | .error _ => []
  | .ok (_,tables) =>
    match tables.getLast? with
    | none => []
    | some t => (List.range t.heads.size).flatMap fun j => (t.path j).getD []

private theorem one_bucket (xs : List Nat) (path : Nat → List Nat) (p : Nat → Bool) (j : Nat)
    (distinct : xs.Nodup) (only : ∀ k ∈ xs, k ≠ j → (path k).filter p = []) :
    (xs.flatMap path).filter p = if j ∈ xs then (path j).filter p else [] := by
  induction xs with
  | nil => simp
  | cons k xs ih =>
    obtain ⟨miss,rest⟩ := List.nodup_cons.mp distinct
    rw [List.flatMap_cons, List.filter_append, ih rest (fun u hu => only u (by simp [hu]))]
    by_cases same : k = j
    · subst k
      simp [miss]
    · rw [only k (by simp) same]
      simp [Ne.symm same]

/-- Filtering the complete table order by one name preserves the precise
sequence of eligible aliases from the one bucket the loader visits. -/
theorem chain_order {t : Table} {names : List NameBytes} {exports : List Nat}
    (ok : t.valid names exports) (n : NameBytes) :
    ((List.range t.heads.size).flatMap fun j => (t.path j).getD []).filter
      (fun i => decide (names[i]? = some n) && decide (i ∈ exports)) =
      t.candidates names exports n := by
  let p := fun i => decide (names[i]? = some n) && decide (i ∈ exports)
  have only (k : Nat) (hk : k ∈ List.range t.heads.size) (ne : k ≠ t.bucket n) :
      ((t.path k).getD []).filter p = [] := by
    have good := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp
      ((Bool.and_eq_true _ _).mp ok).1).1 k hk
    unfold bucketOK at good
    cases h : t.path k with
    | none => simp
    | some rows =>
      simp only [h, List.all_eq_true] at good
      apply List.filter_eq_nil_iff.mpr
      intro i hi yes
      have actual := of_decide_eq_true ((Bool.and_eq_true _ _).mp yes).1
      have same := good i hi
      simp only [actual, Bool.and_eq_true, beq_iff_eq] at same
      exact ne same.1.1.symm
  rw [one_bucket _ _ p (t.bucket n) (List.nodup_range) only]
  by_cases bloom : t.bloomOK n = true
  · unfold Table.candidates
    rw [ite_eq_left bloom]
    split
    · apply List.filter_congr
      intro i _
      by_cases hit : p i = true
      · have row := (candidates_exact ok n i).mpr (by
          simp only [p, Bool.and_eq_true, decide_eq_true_eq] at hit
          exact hit.symm)
        rw [Table.candidates, ite_eq_left bloom] at row
        exact hit.trans (List.mem_filter.mp row).2.symm
      · simp only [p, Bool.and_eq_true, decide_eq_true_eq, not_and] at hit
        by_cases name : names[i]? = some n
        · simp [p,hit name]
        · simp [p,name]
    · rename_i absent
      have out := Nat.le_of_not_gt (mt List.mem_range.mpr absent)
      simp [Table.path, getElem?_neg t.heads (t.bucket n) (Nat.not_lt_of_ge out)]
  · have miss (i : Nat) (yes : p i) : False := by
      have row := (candidates_exact ok n i).mpr (by
        simp only [p, Bool.and_eq_true, decide_eq_true_eq] at yes
        exact yes.symm)
      simp [Table.candidates, bloom] at row
    rw [Table.candidates,ite_eq_right bloom]
    split
    · exact List.filter_eq_nil_iff.mpr (fun i _ => miss i)
    · rfl

end HashIndex

/-- All tables advertised by the file must agree, even when they
traverse collisions in different orders. -/
theorem hashes_exact {b : ByteArray} {ss : List Segment} {ts : Tags}
    {names : List NameBytes} {exports : List Nat} (ok : checkHashes b ss ts names exports) :
    hashCount b ss ts = .ok names.length ∧ ∃ tables,
      HashIndex.decode b ss ts = .ok (names.length, tables) ∧ tables ≠ [] ∧
      ∀ t ∈ tables, ∀ n i, i ∈ t.candidates names exports n ↔ i ∈ exports ∧ names[i]? = some n := by
  cases h : HashIndex.decode b ss ts with
  | error => simp [checkHashes, h] at ok
  | ok pair =>
    obtain ⟨count,tables⟩ := pair
    simp only [checkHashes, h, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ok
    have eq := ok.1.1
    subst count
    refine ⟨by rw [hashCount, h]; rfl, tables, rfl, ?_, fun t ht => HashIndex.candidates_exact (ok.2 t ht)⟩
    intro empty
    simp [empty] at ok

theorem order_exact {b : ByteArray} {ss : List Segment} {ts : Tags}
    {names : List NameBytes} {exports : List Nat} (ok : checkHashes b ss ts names exports) :
    ∃ tables t, HashIndex.decode b ss ts = .ok (names.length,tables) ∧
      tables.getLast? = some t ∧ ∀ n,
      (HashIndex.order b ss ts).filter (fun i => decide (names[i]? = some n) && decide (i ∈ exports)) =
        t.candidates names exports n := by
  obtain ⟨tables,decoded,nonempty,_⟩ := (hashes_exact ok).2
  cases h : tables.getLast? with
  | none => exact False.elim (nonempty (List.getLast?_eq_none_iff.mp h))
  | some t =>
    have ht : t ∈ tables := by
      obtain ⟨_,eq⟩ := List.getLast?_eq_some_iff.mp h
      simp [eq]
    simp only [checkHashes,decoded,Bool.and_eq_true,List.all_eq_true] at ok
    refine ⟨tables,t,decoded,h,fun n => ?_⟩
    simp only [HashIndex.order,decoded,h]
    exact HashIndex.chain_order (ok.2 t ht) n

end Relr.Dynamic

namespace Relr.Dynamic.HashIndex.Examples

-- Both "a" rows are exports with the same raw name, as for two versions.
-- "b" collides with them in the GNU fingerprint. SysV visits 3,2,1 and
-- GNU visits 1,2,3. The three .dynsym entries follow the null symbol.
private def sysv := [1,4,3,0,0,1,2]
private def mask : Nat := 2^6 + 2^7 + 2^24
private def gnu := [1,1,1,6,mask,0,1,177670,177670,177671]
private def file (s g : List Nat) (size := 96) (link := 2)
    (short := 3) (extended := 0) : ByteArray :=
  let hashes := serialize 4 false (s ++ g)
  let data := serialize 8 false [0,0,0,0,0,256,0,64*2^16 + short*2^32] ++
    hashes ++ List.replicate (192-hashes.length) 0 ++
    serialize 8 false [0,0,0,0,extended,0,0,0, 11*2^32,2,144,144,size,link,8,24,
      3*2^32,2,240,240,16,0,1,0]
  ⟨(data.map UInt8.ofNat).toArray⟩
private def ss : List Mapping.Segment := [⟨1,0,0,256,256⟩]
private def metadata : Elf.Tags := [(6,144),(11,24),(5,240),(10,16)]
private def ts : Elf.Tags := [(4,64),(0x6ffffef5,92)]
private def names : List NameBytes := [[],[97],[98],[97]]
private def valid (s g : List Nat) (tags := ts) :=
  checkHashes (file s g) ss (tags ++ metadata) names [1,2,3]

#guard valid sysv gnu ts
#guard valid sysv gnu ts.tail
#guard valid sysv gnu (ts.take 1)
#guard !valid sysv gnu []
#guard !(valid (sysv.set 4 3) gnu) -- cycle
#guard !(valid (sysv.set 3 1) gnu) -- null chain
#guard !(valid (sysv.set 2 2) gnu) -- missed head
#guard !(valid (sysv.set 2 4) gnu) -- index outside table
#guard !(valid sysv (gnu.set 3 32)) -- invalid bloom shift
#guard !(valid sysv (gnu.set 4 (mask - 2^24))) -- second bloom bit
#guard !(valid sysv (gnu.set 4 (mask - 2^7))) -- first bloom bit
#guard !(valid sysv (gnu.set 6 2)) -- skipped first symbol
#guard !(valid sysv (gnu.set 7 177672)) -- stale fingerprint
#guard !(valid sysv (gnu.set 8 177671)) -- premature end
#guard !(valid sysv (gnu.set 9 177670)) -- no terminator

-- Swapping the heads preserves full coverage and all hash fingerprints.
-- Only the congruence between hash and bucket detects these changes.
#guard valid [2,4,2,3,0,0,0,1] [] (ts.take 1)
#guard !(valid [2,4,3,2,0,0,0,1] [] (ts.take 1))
private def pair (a b : Nat) :=
  checkHashes (file [] [2,1,1,6,mask,0,a,b,177670,177671,177671]) ss ((0x6ffffef5,64)::metadata)
    [[],[97],[97],[98]] [1,2,3]
#guard pair 1 3
#guard !(pair 3 1)

private def both : Bool := match decode (file sysv gnu) ss (ts ++ metadata) with
  | .ok (4,[s,g]) =>
    s.candidates names [1,2,3] [97] == [3,1] &&
    g.candidates names [1,2,3] [97] == [1,3] &&
    s.candidates names [1,2,3] [99] == [] &&
    g.candidates names [1,3] [98] == []
  | _ => false

#guard both

-- When only GNU hash is present, neither omission of the last alias
-- nor truncation of the symbol manifest may hide a physical row.
private def onlyGnu := ts.tail ++ metadata
#guard !(valid sysv (gnu.set 8 177671) ts.tail)
#guard !(checkHashes (file sysv (gnu.set 8 177671)) ss onlyGnu (names.take 3) [1,2])
#guard !(valid sysv (gnu.set 6 0) ts.tail)
#guard !(checkHashes (file sysv gnu 72) ss onlyGnu names [1,2,3])
#guard !(checkHashes (file sysv gnu 95) ss onlyGnu names [1,2,3])
#guard !(checkHashes (file sysv gnu 96 1) ss onlyGnu names [1,2,3])
#guard !(checkHashes (file sysv gnu) ss onlyGnu (names ++ [[99]]) [1,2,3])
#guard !(checkHashes (file sysv gnu) ss ((6,145)::onlyGnu) names [1,2,3])

-- No hashed definitions. Unreferenced imports beyond GNU symoffset
-- still contribute to the symbol count. An omitted export is rejected.
private def emptyGnu := file sysv [1,1,1,0,0,0,0]
#guard checkHashes emptyGnu ss onlyGnu names []
#guard (hashCount emptyGnu ss onlyGnu).toOption == some 4
#guard !checkHashes emptyGnu ss onlyGnu names [3]
#guard order (file sysv gnu) ss (ts ++ metadata) == [1,2,3]
#guard order (file sysv gnu) ss (ts.take 1 ++ metadata) == [3,2,1]

-- Use the escape form even for a compact table. Check the full
-- extended size before enumerating section headers.
#guard checkHashes (file sysv gnu 96 2 0 3) ss onlyGnu names [1,2,3]
#guard !checkHashes (file sysv gnu 96 2 0 0) ss onlyGnu names [1,2,3]
#guard !checkHashes (file sysv gnu 96 2 0 (2^64-1)) ss onlyGnu names [1,2,3]

private def stripped (short : Nat) : ByteArray :=
  let b := file sysv gnu 96 2 short
  b.set! 41 0

#guard checkHashes (stripped 0) ss (ts ++ metadata) names [1,2,3]
#guard checkHashes (stripped 0) ss (ts.take 1 ++ metadata) names [1,2,3]
-- This synthetic table contains only zero rows. A run of padding
-- cannot be used as the adjacent symbol inventory.
#guard !checkHashes (stripped 0) ss onlyGnu names [1,2,3]
#guard !checkHashes (stripped 3) ss (ts ++ metadata) names [1,2,3]

end Relr.Dynamic.HashIndex.Examples
