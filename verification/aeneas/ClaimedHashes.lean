import GnuTable
import SysvTable
import HashNames
import SysvNames
import SystemLinkHashTables

/-! From the hash tables that Bald writes to the condition "hash tables" of `TablesClaim`: in a file with the table, the claim's reader finds every symbol. -/
open Aeneas Aeneas.Std
open Relr Relr.Mapping
open SystemLink.VersionBytes (Has octets_length)
open SystemLink.SymbolRows (Stored row_read)
open SystemLink.Stages
open SystemLink.HashTables
namespace ClaimedHashes

theorem back : ∀ l : List Std.U8, octets l.length (Stub.unsigned l) = l.map UScalar.val
  | [] => rfl
  | x :: l => by
    have small : x.val < 256 := by scalar_tac
    simp only [List.length_cons,Stub.unsigned,octets,List.map_cons]
    rw [show (x.val+256*Stub.unsigned l) % 256 = x.val by omega,show (x.val+256*Stub.unsigned l)/256 = Stub.unsigned l by omega,back l]

theorem below : ∀ l : List Std.U8, Stub.unsigned l < 256^l.length
  | [] => by simp [Stub.unsigned]
  | x :: l => by
    have small : x.val < 256 := by scalar_tac
    have := below l
    simp only [List.length_cons,Stub.unsigned,Nat.pow_succ]
    omega

/-- The number that a loader reads in the table. -/
theorem read_at {b : ByteArray} {off k n : Nat} {table : List Std.U8} (has : Has b off (table.map UScalar.val)) (room : k+n ≤ table.length) :
    Elf.number b (off+k) n = Stub.unsigned ((table.drop k).take n) := by
  have size : ((table.drop k).take n).length = n := by simp; omega
  have cut : table.map UScalar.val = (table.take k).map UScalar.val ++ octets n (Stub.unsigned ((table.drop k).take n)) ++ ((table.drop k).drop n).map UScalar.val := by
    have := back ((table.drop k).take n)
    rw [size] at this
    rw [this,← List.map_append,← List.map_append,List.append_assoc,List.take_append_drop,List.take_append_drop]
  have small := below ((table.drop k).take n)
  rw [size] at small
  rw [cut] at has
  have part := has.part
  rw [List.length_map,List.length_take,Nat.min_eq_left (by omega)] at part
  exact part.value small

variable {t : LoadedTables} {rows : List SystemLink.SymbolRows.Row} {names : Nat → Option (List Nat)} {numbers : List Nat}

/-- A symbol that a loader looks for has a section or an address. -/
theorem looked_row (file : Stored t rows names numbers) (small : ∀ r ∈ rows, r.Small) (named : ∀ r ∈ rows, (names r.name).isSome = true) (each : ∀ n ∈ numbers, n < 2^16)
    {i : Nat} (lt : i < rows.length) : ∃ r text s, rows[i]? = some r ∧ names r.name = some text ∧ t.symbol i = some s ∧ s.name = text ∧
      (Looked t i → r.place ≠ 0 ∨ r.value ≠ 0) := by
  have at_ := List.getElem?_eq_getElem lt
  have mem := List.mem_of_getElem? at_
  obtain ⟨text,name_⟩ := Option.isSome_iff_exists.1 (named _ mem)
  have read := (row_read file at_ (small _ mem) name_ each).1
  refine ⟨_,text,_,at_,name_,read,rfl,?_⟩
  rintro ⟨s,is,use⟩
  rw [read,Option.some.injEq] at is
  subst is
  simpa using use

/-- The GNU table. -/
theorem gnu_right (file : Stored t rows names numbers) (small : ∀ r ∈ rows, r.Small) (named : ∀ r ∈ rows, (names r.name).isSome = true) (each : ∀ n ∈ numbers, n < 2^16)
    {table : List Std.U8} {buckets first filters count k p off : Nat} {hashes : List Nat} (filled : GnuTable.Filled buckets first filters count hashes table)
    (some_ : 0 < buckets) (positive : 0 < first) (pow : filters = 2^k) (mapped : mapRange t.view.segments t.bytes.size p table.length = some off)
    (has : Has t.bytes off (table.map UScalar.val)) (all_ : first+count = rows.length)
    (own : ∀ n g r text, hashes[n]? = some g → rows[first+n]? = some r → names r.name = some text → g = Relr.Dynamic.HashIndex.gnuHash text)
    (late : ∀ (i : Nat) r, rows[i]? = some r → r.place ≠ 0 ∨ r.value ≠ 0 → first ≤ i) : Gnu t rows.length p := by
  obtain ⟨written,size,long⟩ := filled
  have some' : 0 < filters := by rw [pow]; exact Nat.two_pow_pos k
  have w4 {j : Nat} (room : j+4 ≤ table.length) : Elf.number t.bytes (off+j) 4 = LeFields.word table j := read_at has room
  have w8 {j : Nat} (room : j+8 ≤ table.length) : Elf.number t.bytes (off+j) 8 = GnuTable.long table j := read_at has room
  have found : GnuTable.Written (fun i => Elf.number t.bytes (off+i) 4) (fun i => Elf.number t.bytes (off+i) 8) buckets first filters hashes := by
    obtain ⟨a,b,c,d,ordered,starts,chained,bits⟩ := written
    refine ⟨by rw [w4 (by omega)]; exact a,by rw [w4 (by omega)]; exact b,by rw [w4 (by omega)]; exact c,by rw [w4 (by omega)]; exact d,ordered,?_,?_,?_⟩
    · intro b lt
      have := starts b lt
      dsimp only at this ⊢
      rw [w4 (by omega)]; exact this
    · intro n h is
      have lt := (List.getElem?_eq_some_iff.1 is).1
      have := chained n h is
      dsimp only at this ⊢
      rw [w4 (by omega)]; exact this
    · intro h mem
      have := bits h mem
      have lt := Nat.mod_lt (h/64) some'
      rw [w8 (by omega)]; exact this
  obtain ⟨tab,read,holds⟩ := GnuTable.read some_ positive pow (by rw [long,← size]; exact mapped) found
  rw [long,all_] at read
  refine ⟨tab,buckets,first,hashes,read,holds,by rw [long,all_],fun n g is => ?_,fun i lt looked => ?_⟩
  · have lt := (List.getElem?_eq_some_iff.1 is).1
    obtain ⟨r,text,s,at_,name_,sym,same,-⟩ := looked_row file small named each (i := first+n) (by omega)
    exact ⟨s,sym,by rw [same]; exact (own n g r text is at_ name_).symm⟩
  · obtain ⟨r,text,s,at_,-,-,-,use⟩ := looked_row file small named each lt
    exact late i r at_ (use looked)

/-- The SysV table. -/
theorem sysv_right (file : Stored t rows names numbers) (small : ∀ r ∈ rows, r.Small) (named : ∀ r ∈ rows, (names r.name).isSome = true) (each : ∀ n ∈ numbers, n < 2^16)
    {table : List Std.U8} {buckets p off : Nat} {hashes : List Nat} (written : SysvTable.Written (LeFields.word table) buckets hashes) (size : table.length = 8+4*buckets+4*(hashes.length+1))
    (some_ : 0 < buckets) (mapped : mapRange t.view.segments t.bytes.size p table.length = some off) (has : Has t.bytes off (table.map UScalar.val))
    (all_ : hashes.length+1 = rows.length)
    (own : ∀ n g r text, hashes[n]? = some g → rows[n+1]? = some r → names r.name = some text → g = Relr.Dynamic.HashIndex.sysvHash text)
    (empty : ∀ r, rows[0]? = some r → r.place = 0 ∧ r.value = 0) : Sysv t rows.length p := by
  have w4 {j : Nat} (room : j+4 ≤ table.length) : Elf.number t.bytes (off+j) 4 = LeFields.word table j := read_at has room
  have found : SysvTable.Written (fun i => Elf.number t.bytes (off+i) 4) buckets hashes := by
    obtain ⟨a,b,starts,null,chained⟩ := written
    refine ⟨by rw [w4 (by omega)]; exact a,by rw [w4 (by omega)]; exact b,fun b lt => ?_,by rw [w4 (by omega)]; exact null,fun n h is => ?_⟩
    · have := starts b lt
      rw [w4 (by omega)]; exact this
    · have lt := (List.getElem?_eq_some_iff.1 is).1
      have := chained n h is
      rw [w4 (by omega)]; exact this
  obtain ⟨tab,read,limit,holds⟩ := SysvTable.read some_ (by rw [← size]; exact mapped) found
  refine ⟨tab,buckets,hashes,read,holds,by rw [limit,all_],all_,fun n g is => ?_,fun looked => ?_⟩
  · have lt := (List.getElem?_eq_some_iff.1 is).1
    obtain ⟨r,text,s,at_,name_,sym,same,-⟩ := looked_row file small named each (i := n+1) (by omega)
    exact ⟨s,sym,by rw [same]; exact (own n g r text is at_ name_).symm⟩
  · obtain ⟨r,text,s,at_,-,-,-,use⟩ := looked_row file small named each (i := 0) (by omega)
    obtain ⟨a,b⟩ := empty r at_
    rcases use looked with h | h
    · exact h a
    · exact h b

#print axioms gnu_right
#print axioms sysv_right
end ClaimedHashes
