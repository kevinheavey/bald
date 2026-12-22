import RelrStrings
import RelrDynamic

/-!
ELF64 headers and dependency names. DT_NEEDED is repeatable and its order
determines the order of discovery. The relative-only reader rejects all
duplicate tags, so this reader shares its mapping primitives but handles
the dynamic rows separately.
-/
namespace Relr.Dynamic

open Mapping Elf

structure DynDir where
  ss : List Segment
  dyn : Segment
  ts : Tags
  strs : Table
  soname : NameBytes
  needed : List NameBytes
  deriving DecidableEq, Repr

/-- ET_DYN includes both position-independent executables and DSOs.
DF_1_PIE belongs to the file, independently of its SONAME or path. -/
def DynDir.pie (d : DynDir) := ((d.ts.lookup 0x6ffffffb).getD 0).testBit 27

def DynDir.noDelete (d : DynDir) := ((d.ts.lookup 0x6ffffffb).getD 0).testBit 3
def DynDir.noOpen (d : DynDir) := ((d.ts.lookup 0x6ffffffb).getD 0).testBit 6

/-- Both DT_SYMBOLIC and DF_SYMBOLIC put the caller before the global
scope. Function-only local binding does not set a runtime flag. -/
def DynDir.symbolic (d : DynDir) :=
  (d.ts.lookup 16).isSome || ((d.ts.lookup 30).getD 0).testBit 1

structure DynSym where
  name : NameBytes
  info : Nat
  visibility : Nat
  shndx : Nat
  value : Nat
  deriving DecidableEq, Repr

namespace Dir

def headers (b : ByteArray) : List Segment :=
  (List.range (number b 56 2)).map fun i => header b 8 (number b 32 8 + i*56)

/-- All file-backed pairs including any bytes following the terminator. -/
def rows (b : ByteArray) (s : Segment) : Tags :=
  (List.range (s.filesz / 16)).map fun i =>
    let p := s.offset + i*16
    (number b p 8, number b (p+8) 8)

def offsets (ts : Tags) : List Nat :=
  (ts.filter fun t => t.1 == 1).map Prod.snd

def singletons (ts : Tags) : List Nat :=
  (ts.filter fun t => t.1 != 1).map Prod.fst

def nameAt (b : ByteArray) (t : Table) (i : Nat) : Except String NameBytes := do
  let some stop := terminator b (t.offset+i) (t.size-i) | throw "invalid or unterminated dynamic name"
  return Store.read (bytes b) (t.offset+i) (stop-(t.offset+i))

def library (b : ByteArray) (t : Table) (i : Nat) : Except String NameBytes := do
  let name ← nameAt b t i
  need (!name.isEmpty) "empty library name"
  return name

def symbolAt (b : ByteArray) (t : Table) (p : Nat) : Except String DynSym := do
  let name ← nameAt b t (number b p 4)
  -- PPC64 ELFv2 stores the local entry offset in st_other[7:5].
  -- An external reference still uses the global entry point in st_value.
  let raw := number b (p+5) 1
  let other := if number b 18 2 == 21 then raw % 32 else raw
  need (other < 4) "unsupported st_other flags"
  return ⟨name,number b (p+4) 1,other,number b (p+6) 2,number b (p+8) 8⟩

end Dir

private def identityName (b : ByteArray) (ts : Tags) (strs : Table)
    (fallback : Option NameBytes) : Except String NameBytes := do
  match ts.lookup 14 with
  | some idx => Dir.library b strs idx
  | none =>
    let some path := fallback | throw "missing DT_SONAME"
    need (!path.isEmpty) "empty fallback identity"
    return path

def readDirTarget (ty machine : Nat) (b : ByteArray) (fallback : Option NameBytes) : Except String DynDir := do
  let u := number b
  need (b.size ≥ 64 && u 0 4 == 0x464c457f && u 4 3 == 0x010102 &&
    u 16 2 == ty && u 18 2 == machine && u 20 4 == 1 && u 52 2 == 64) "unexpected ELF64 target or object type"
  need (u 54 2 == 56 && u 32 8 ≥ 64 && u 56 2 < 65535 &&
    u 32 8 + u 56 2 * 56 ≤ b.size) "bad program headers"
  let ss := Dir.headers b
  need (layoutOk ss b.size) "invalid or overlapping loads"
  let [dyn] := ss.filter (fun s => s.kind == 2) | throw "expected one PT_DYNAMIC"
  need (dyn.filesz % 16 == 0 && dyn.offset + dyn.filesz ≤ b.size &&
    dyn.filesz ≤ dyn.memsz && mapRange ss b.size dyn.vaddr dyn.filesz == some dyn.offset)
    "invalid PT_DYNAMIC"
  let raw := Dir.rows b dyn
  need ((raw.find? (fun t => t.1 == 0)).isSome) "unterminated PT_DYNAMIC"
  let ts := raw.takeWhile (fun t => t.1 != 0)
  need (decide (Dir.singletons ts).Nodup) "duplicate singleton dynamic tag"
  let some addr := ts.lookup 5 | throw "missing DT_STRTAB"
  let some size := ts.lookup 10 | throw "missing DT_STRSZ"
  let some off := mapRange ss b.size addr size | throw "unmapped DT_STRTAB"
  need (size > 0 && bytes b off == 0 && bytes b (off+size-1) == 0) "bad dynamic strings"
  let strs := Table.mk addr off size
  let soname ← identityName b ts strs fallback
  let needed ← (Dir.offsets ts).mapM (Dir.library b strs)
  return ⟨ss,dyn,ts,strs,soname,needed⟩

def readDirAt := readDirTarget 3 62
def readDirExe := readDirTarget 2 62

def readDir (b : ByteArray) := readDirAt b none

def readSymbols (b : ByteArray) (d : DynDir) (count : Nat) : Except String (List DynSym) := do
  let some addr := d.ts.lookup 6 | throw "missing DT_SYMTAB"
  need (count > 0 && d.ts.lookup 11 == some 24) "invalid symbol count or DT_SYMENT"
  let some off := mapRange d.ss b.size addr (count*24) | throw "unmapped DT_SYMTAB"
  need (number b off 24 == 0) "invalid null symbol"
  (List.range count).mapM fun i => Dir.symbolAt b d.strs (off+i*24)

namespace Dir

theorem bound {α β : Type} {p : Except String α}
    {k : α → Except String β} {y : β}
    (ok : (p >>= k) = .ok y) : ∃ x, p = .ok x ∧ k x = .ok y := by
  cases p with
  | error => cases ok
  | ok x => exact ⟨x,rfl,ok⟩

private theorem passed {β : Type} {cond : Bool} {msg : String}
    {k : Unit → Except String β} {y : β}
    (ok : (need cond msg >>= k) = .ok y) : cond ∧ k () = .ok y := by
  cases cond
  · cases ok
  · exact ⟨rfl,ok⟩

theorem mapped {α β : Type} {f : α → Except String β} {xs : List α} {ys : List β}
    (ok : xs.mapM f = .ok ys) : ys.length = xs.length ∧
    ∀ (i : Nat) x, xs[i]? = some x → ∃ y, ys[i]? = some y ∧ f x = .ok y := by
  induction xs generalizing ys with
  | nil =>
    cases ok
    simp
  | cons a xs ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨y,hy,h⟩ := bound ok
    obtain ⟨ys',tail,h⟩ := bound h
    cases h
    obtain ⟨len,each⟩ := ih tail
    constructor
    · simp [len]
    · rintro (_|i) x hx
      · simp at hx
        exact ⟨y,by simp,hx ▸ hy⟩
      · simpa using each i x (by simpa using hx)

/-- Successful reads select exactly the nonzero bytes up to the first
terminator, entirely within the mapped string table. -/
structure StringAt (b : ByteArray) (t : Table) (i : Nat) (name : NameBytes) : Prop where
  fits : i + name.length < t.size
  content : name = Store.read (bytes b) (t.offset+i) name.length
  nonzero : ∀ j < name.length, bytes b (t.offset+i+j) ≠ 0
  terminated : bytes b (t.offset+i+name.length) = 0

theorem name_sound {b : ByteArray} {t : Table} {i : Nat} {name : NameBytes}
    (ok : nameAt b t i = .ok name) : StringAt b t i name := by
  unfold nameAt at ok
  split at ok
  · rename_i stop found
    cases ok
    obtain ⟨lo,hi,term,body⟩ := (terminator_iff ..).mp found
    constructor
    · simp only [Store.read, List.length_map, List.length_range]
      omega
    · simp [Store.read]
    · simp only [Store.read, List.length_map, List.length_range]
      intro j hj
      exact body _ (by omega) (by omega)
    · simp only [Store.read, List.length_map, List.length_range, Nat.add_sub_of_le lo]
      exact term
  · cases ok

theorem name_complete {b : ByteArray} {t : Table} {i : Nat} {name : NameBytes}
    (h : StringAt b t i name) : nameAt b t i = .ok name := by
  have term : terminator b (t.offset+i) (t.size-i) = some (t.offset+i+name.length) := by
    have fits := h.fits
    refine (terminator_iff ..).mpr ⟨by omega,by omega,h.terminated,?_⟩
    intro j lo hi
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le lo
    exact h.nonzero k (by omega)
  unfold nameAt
  rw [term]
  simp only [Nat.add_sub_cancel_left,pure,Except.pure,Except.ok.injEq]
  exact h.content.symm

private theorem library_sound {b : ByteArray} {t : Table} {i : Nat} {name : NameBytes}
    (ok : library b t i = .ok name) : name ≠ [] ∧ StringAt b t i name := by
  unfold library at ok
  obtain ⟨n,h,tail⟩ := bound ok
  obtain ⟨nz,tail⟩ := passed tail
  cases tail
  exact ⟨by simpa using nz, name_sound h⟩

private theorem terminated {raw : Tags} (h : (raw.find? fun t => t.1 == 0).isSome) :
    ∃ extra rest, raw = (raw.takeWhile fun t => t.1 != 0) ++ (0,extra) :: rest ∧
      ∀ t ∈ (raw.takeWhile fun t => t.1 != 0), t.1 ≠ 0 := by
  obtain ⟨⟨tag,extra⟩,found⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨z,pre,post,eq,part⟩ := List.find?_eq_some_iff_append.mp found
  simp at z
  subst tag
  have nz (t) (ht : t ∈ pre) : t.1 ≠ 0 := by simpa using part t ht
  have take : (raw.takeWhile fun t => t.1 != 0) = pre := by
    rw [eq, List.takeWhile_append_of_pos (by intro a ha; simpa using nz a ha)]
    simp
  rw [take]
  exact ⟨extra,post,eq,nz⟩

end Dir

/-- Exact dependency sequence including repeated names, with row and
string witnesses taken directly from the input bytes. -/
private theorem identity_sound {b : ByteArray} {ts : Tags} {strs : Table}
    {f : Option NameBytes} {name : NameBytes} (ok : identityName b ts strs f = .ok name) :
    name ≠ [] ∧ ((∃ i, ts.lookup 14 = some i ∧ Dir.StringAt b strs i name) ∨
      (ts.lookup 14 = none ∧ f = some name)) := by
  unfold identityName at ok
  split at ok
  · rename_i i h
    exact ⟨(Dir.library_sound ok).1,.inl ⟨i,h,(Dir.library_sound ok).2⟩⟩
  · rename_i h
    split at ok
    · obtain ⟨nz,rest⟩ := Dir.passed ok
      cases rest
      exact ⟨by simpa using nz, .inr ⟨h,rfl⟩⟩
    · cases ok

structure DirectoryFor (ty machine : Nat) (b : ByteArray) (fallback : Option NameBytes) (d : DynDir) : Prop where
  target : number b 16 2 = ty ∧ number b 18 2 = machine ∧ number b 4 3 = 0x010102
  fits : number b 32 8 + number b 56 2 * 56 ≤ b.size
  headers : d.ss = Dir.headers b
  loads : layoutOk d.ss b.size
  dynamic : d.ss.filter (fun s => s.kind == 2) = [d.dyn]
  whole : d.dyn.filesz % 16 = 0
  mapped : mapRange d.ss b.size d.dyn.vaddr d.dyn.filesz = some d.dyn.offset
  pairs : ∃ extra rest, Dir.rows b d.dyn = d.ts ++ (0,extra) :: rest ∧
    ∀ t ∈ d.ts, t.1 ≠ 0
  unique : (Dir.singletons d.ts).Nodup
  strings : d.ts.lookup 5 = some d.strs.address ∧ d.ts.lookup 10 = some d.strs.size ∧
    mapRange d.ss b.size d.strs.address d.strs.size = some d.strs.offset
  soname : d.soname ≠ [] ∧ ((∃ idx, d.ts.lookup 14 = some idx ∧
    Dir.StringAt b d.strs idx d.soname) ∨ (d.ts.lookup 14 = none ∧ fallback = some d.soname))
  count : d.needed.length = (Dir.offsets d.ts).length
  sequence : ∀ (i : Nat) idx, (Dir.offsets d.ts)[i]? = some idx →
    ∃ name, d.needed[i]? = some name ∧ name ≠ [] ∧ Dir.StringAt b d.strs idx name

open Dir in
theorem readDirTarget_sound {ty machine : Nat} {b : ByteArray} {fallback : Option NameBytes} {d : DynDir}
    (ok : readDirTarget ty machine b fallback = .ok d) : DirectoryFor ty machine b fallback d := by
  unfold readDirTarget at ok
  obtain ⟨target,h⟩ := passed ok
  obtain ⟨ph,h⟩ := passed h
  obtain ⟨loads,h⟩ := passed h
  split at h
  case _ =>
    rename_i dyn segment
    obtain ⟨range,h⟩ := passed h
    obtain ⟨term,h⟩ := passed h
    obtain ⟨unique,h⟩ := passed h
    split at h <;> try cases h
    rename_i addr table
    split at h <;> try cases h
    rename_i size len
    split at h <;> try cases h
    rename_i off offEq
    obtain ⟨_,h⟩ := passed h
    obtain ⟨name,found,h⟩ := bound h
    obtain ⟨deps,got,h⟩ := bound h
    cases h
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at target ph range
    obtain ⟨count,each⟩ := mapped got
    refine ⟨⟨target.1.1.1.2,target.1.1.2,target.1.1.1.1.2⟩,ph.2,rfl,loads,segment,
      range.1.1.1,range.2,terminated term,of_decide_eq_true unique,⟨table,len,offEq⟩,
      identity_sound found,count,?_⟩
    intro i j hj
    obtain ⟨x,hx,read⟩ := each i j hj
    exact ⟨x,hx,library_sound read⟩
  case _ => cases h

abbrev DirectorySoundAt := DirectoryFor 3 62

theorem readDirAt_sound {b : ByteArray} {fallback : Option NameBytes} {d : DynDir}
    (ok : readDirAt b fallback = .ok d) : DirectorySoundAt b fallback d :=
  readDirTarget_sound ok

theorem readDirExe_sound {b : ByteArray} {fallback : Option NameBytes} {d : DynDir}
    (ok : readDirExe b fallback = .ok d) : DirectoryFor 2 62 b fallback d :=
  readDirTarget_sound ok

abbrev DirectorySound (b : ByteArray) (d : DynDir) := DirectorySoundAt b none d

theorem readDir_sound {b : ByteArray} {d : DynDir} (ok : readDir b = .ok d) :
    DirectorySound b d := readDirAt_sound ok

structure SymbolsSound (b : ByteArray) (d : DynDir) (count : Nat) (xs : List DynSym) : Prop where
  stride : d.ts.lookup 11 = some 24
  length : xs.length = count
  rows : ∃ addr off, d.ts.lookup 6 = some addr ∧
    mapRange d.ss b.size addr (count*24) = some off ∧ number b off 24 = 0 ∧
    ∀ i < count, ∃ s, xs[i]? = some s ∧
      let p := off+i*24
      Dir.StringAt b d.strs (number b p 4) s.name ∧ s.info = number b (p+4) 1 ∧
      s.visibility = (if number b 18 2 == 21 then number b (p+5) 1 % 32 else number b (p+5) 1) ∧
      s.visibility < 4 ∧ s.shndx = number b (p+6) 2 ∧
      s.value = number b (p+8) 8

open Dir in
theorem readSymbols_sound {b : ByteArray} {d : DynDir} {count : Nat} {xs : List DynSym}
    (ok : readSymbols b d count = .ok xs) : SymbolsSound b d count xs := by
  unfold readSymbols at ok
  split at ok
  rotate_left
  · cases ok
  rename_i addr addrEq
  obtain ⟨good,h⟩ := passed ok
  split at h
  rotate_left
  · cases h
  rename_i off offEq
  obtain ⟨zero,h⟩ := passed h
  obtain ⟨len,each⟩ := mapped h
  refine ⟨eq_of_beq (Bool.and_eq_true _ _ |>.mp good).2,by simpa using len,
    addr,off,addrEq,offEq,eq_of_beq zero,?_⟩
  intro i hi
  obtain ⟨sym,atIndex,record⟩ := each i i (List.getElem?_range hi)
  unfold symbolAt at record
  obtain ⟨name,read,rest⟩ := bound record
  obtain ⟨vis,rest⟩ := passed rest
  cases rest
  exact ⟨_,atIndex,name_sound read,rfl,rfl,of_decide_eq_true vis,rfl,rfl⟩

-- An ELF with one load, a dynamic directory, strings and two symbols.
-- The extra DT_NEEDED following DT_NULL must remain unobserved.
private def dirFixture (tail : List Nat) (index : Nat := 3) : ByteArray :=
  let n := (10+tail.length)*8
  let str := 176+n
  let len := str+8+48
  let data := serialize 8 false [
    0x010102464c457f, 0, 3+62*2^16+2^32, 0, 64, 0, 64*2^32+56*2^48, 2,
    1+4*2^32, 0, 0, 0, len, len, 8,
    2+4*2^32, 176, 176, 176, n, n, 8] ++
    serialize 8 false ([5,str,10,8,14,1,6,str+8,11,24] ++ tail) ++
    [0,65,0,66,0,67,0,0] ++ serialize 8 false [0,0,0,index+16*2^32,0,0]
  ⟨(data.map UInt8.ofNat).toArray⟩

#guard ((readDir (dirFixture [1,5,1,3,1,5,0,0,1,3])).toOption.map DynDir.needed) =
  some [[67],[66],[67]]
#guard (readDir (dirFixture [1,3])).toOption = none
#guard (readDir (dirFixture [14,1,0,0])).toOption = none
#guard (readDir (dirFixture [1,8,0,0])).toOption = none
#guard (readDir (dirFixture [1,0,0,0])).toOption = none

private def fixtureSymbols (index count : Nat) :=
  let b := dirFixture [0,0] index
  (readDir b).toOption.bind fun d => (readSymbols b d count).toOption

#guard (fixtureSymbols 3 2).map (List.map DynSym.name) = some [[],[66]]
#guard fixtureSymbols 8 2 = none
#guard fixtureSymbols 3 3 = none

end Relr.Dynamic
