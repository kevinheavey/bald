import RelrDynamic

/-! A sectionless GNU-only image has no nchain. Accept a tightly
packed ELF64 symbol table ending at the next known lookup table.
The bound does not depend on any bucket, chain or terminator. -/
namespace Relr.Dynamic.HashIndex
open Mapping Elf

/-- GNU ld and Bald put the strings next. LLD can put version indices
or the GNU table there. The reference can place the strings first. -/
def neighbors (ts : Tags) (sym : Nat) :=
  ([5,0x6ffffef5,0x6ffffff0].filterMap (ts.lookup ·)).filter (sym < ·)

def otherTables (ts : Tags) :=
  [3,7,17,23,25,26,32,36,0x6ffffffc,0x6ffffffe].filterMap (ts.lookup ·)

def gnuPrefixSize (bloom buckets : Nat) := 16+8*bloom+4*buckets

/-- If GNU hash precedes the symbols, its header and every chain
word must fit before them. A table with all buckets empty needs no
chains, even if GNU ld sets symoffset to one for a file with imports. -/
def separateGnu (b : ByteArray) (ss : List Segment) (p sym n : Nat) : Bool := Id.run do
  if sym+24*n ≤ p then return true
  let some h := mapRange ss b.size p 16 | return false
  let buckets := number b h 4
  let first := number b (h+4) 4
  let bloom := number b (h+8) 4
  let size := gnuPrefixSize bloom buckets
  if sym < p+size then return false
  if p+size+4*(n-first) ≤ sym then return true
  let some off := mapRange ss b.size p size | return false
  return (List.range buckets).all fun i => number b (off+16+8*bloom+4*i) 4 == 0

def Adjacent (b : ByteArray) (ss : List Segment) (ts : Tags) (n : Nat) :=
  ts.lookup 4 = none ∧ (ts.lookup 0x6ffffef5).isSome ∧ ts.lookup 11 = some 24 ∧
  0 < n ∧ 24*n ≤ b.size ∧
  ∃ sym ∈ (ts.lookup 6).toList, sym%8 = 0 ∧
    (neighbors ts sym).min? = some (sym+24*n) ∧
    (∀ p ∈ otherTables ts, p < sym ∨ sym+24*n ≤ p) ∧
    (∀ p ∈ (ts.lookup 5).toList, p+(ts.lookup 10).getD 0 ≤ sym ∨ sym+24*n ≤ p) ∧
    (∀ p ∈ (ts.lookup 0x6ffffff0).toList, p+2*n ≤ sym ∨ sym+24*n ≤ p) ∧
    (∀ p ∈ (ts.lookup 0x6ffffef5).toList, separateGnu b ss p sym n) ∧
  ∃ off ∈ (mapRange ss b.size sym (24*n)).toList,
    mapRange ss b.size (sym+24*n) 1 = some (off+24*n) ∧
    number b off 24 = 0 ∧ (∀ i ∈ List.range (n-1), number b (off+24*(i+1)) 24 ≠ 0)

instance (b ss ts n) : Decidable (Adjacent b ss ts n) := by
  unfold Adjacent
  infer_instance

def adjacentCount (b : ByteArray) (ss : List Segment) (ts : Tags) :
    Except String {n // Adjacent b ss ts n} := do
  let some sym := ts.lookup 6 | throw "missing DT_SYMTAB"
  let some stop := (neighbors ts sym).min? | throw "missing sectionless symbol boundary"
  let n := (stop-sym)/24
  if h : Adjacent b ss ts n then return ⟨n,h⟩
  throw "invalid sectionless symbol boundary"

structure GnuExtent (b : ByteArray) (ss : List Segment) (ts : Tags) (n : Nat) : Prop where
  sectionless : number b 40 8 = 0 ∧ number b 60 2 = 0 ∧ number b 62 2 = 0
  adjacent : Adjacent b ss ts n

/-- Exactly n physical rows fit before the first following lookup
table. Its initial byte immediately follows the last file-backed row. -/
theorem boundary {b ss ts n} (h : GnuExtent b ss ts n) :
    ∃ sym off, ts.lookup 6 = some sym ∧ mapRange ss b.size sym (24*n) = some off ∧
      mapRange ss b.size (sym+24*n) 1 = some (off+24*n) ∧ off+24*n < b.size ∧
      sym+24*n ∈ neighbors ts sym ∧ ∀ q ∈ neighbors ts sym, sym+24*n ≤ q := by
  obtain ⟨_,_,_,_,_,sym,tag,_,near,_,_,_,_,off,rows,next,_⟩ := h.adjacent
  have space := (mapRange_sound next).2
  exact ⟨sym,off,by simpa using tag,by simpa using rows,next,space,List.min?_eq_some_iff.mp near⟩

theorem uniqueCount {b ss ts m n} (x : GnuExtent b ss ts m) (y : GnuExtent b ss ts n) :
    m = n := by
  obtain ⟨a,_,p,_,_,_,ha,la⟩ := boundary x
  obtain ⟨d,_,q,_,_,_,hd,ld⟩ := boundary y
  have eq := Option.some.inj (p.symm.trans q)
  subst d
  have := la _ hd
  have := ld _ ha
  omega

end Relr.Dynamic.HashIndex
