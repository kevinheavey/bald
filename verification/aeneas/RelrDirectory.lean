import RelrSections
import RelrDynsym

/-! Read the section directory after the ELF64 extent check. Use section
zero for extended counts and for the extended section-name table index. -/
open Aeneas Aeneas.Std Result bald_elf_relr
namespace Relr.Extracted.Directory
open Reader Replay Changes.Names InPlace

abbrev Row := decode.Section

def row (s : Bytes) (p : Nat) : Row :=
  ⟨scalar (field s p 4), scalar (field s (p+4) 4), scalar (field s (p+24) 8),
   scalar (field s (p+32) 8), scalar (field s (p+40) 4)⟩

-- Only the checked build uses the addition hypotheses.
set_option linter.unusedSimpArgs false in
theorem rowEq (s : Bytes) (p : Std.Usize) (fits : p.val + 64 ≤ s.val.length) :
    decode.Section.read s p = ok (some (row s p.val)) := by
  have bound := s.property
  obtain ⟨x,r,v⟩ := read32 s p (by omega)
  obtain ⟨a4,b4⟩ := plusSize p 4#usize (by simp; omega)
  obtain ⟨x4,r4,v4⟩ := read32 s (p.wrapping_add 4#usize) (by simp [b4]; omega)
  simp [b4] at v4
  obtain ⟨a24,b24⟩ := plusSize p 24#usize (by simp; omega)
  obtain ⟨x24,r24,v24⟩ := read64 s (p.wrapping_add 24#usize) (by simp [b24]; omega)
  simp [b24] at v24
  obtain ⟨a32,b32⟩ := plusSize p 32#usize (by simp; omega)
  obtain ⟨x32,r32,v32⟩ := read64 s (p.wrapping_add 32#usize) (by simp [b32]; omega)
  simp [b32] at v32
  obtain ⟨a40,b40⟩ := plusSize p 40#usize (by simp; omega)
  obtain ⟨x40,r40,v40⟩ := read32 s (p.wrapping_add 40#usize) (by simp [b40]; omega)
  simp [b40] at v40
  simp [decode.Section.read,row,core.option.Try.branch,lift,a4,a24,a32,a40,
    r,r4,r24,r32,r40,← v,← v4,← v24,← v32,← v40,asScalar]

def readRows (s : Bytes) (p : Nat) : List Nat → Result (List Row)
  | [] => ok []
  | i::is => do
    let x ← decode.Section.read s (idx (p + i * 64))
    match x with
    | none => fail .panic
    | some r =>
      let rest ← readRows s p is
      ok (r :: rest)

theorem readRowsEq (s : Bytes) (p n : Nat) (fits : p + n * 64 ≤ s.val.length)
    (is : List Nat) (valid : ∀ i ∈ is, i < n) :
    readRows s p is = ok (is.map fun i => row s (p + i * 64)) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    have small := valid i (by simp)
    have bound := s.property
    have pos := idxVal (p + i * 64) (by omega)
    have eq := rowEq s (idx (p + i * 64)) (by rw [pos]; omega)
    simp [readRows,eq,pos,ih (fun j h => valid j (by simp [h]))]

structure Table where
  rows : Slice Row
  names : Std.Usize

def pack (rs : List Row) (i : Std.Usize) : Option Table :=
  if h : rs.length ≤ Std.Usize.max then some ⟨Slice.from rs h,i⟩ else none

def count (s : Bytes) (p n : Nat) :=
  if p = 0 then 0 else if n = 0 then field s (p+32) 8 else n

def firstLink (rs : List Row) := (rs.head?.map decode.Section.link).getD 0#u32

def index (encoded : Std.U16) (link : Std.U32) :=
  if encoded = 65535#u16 then UScalar.cast .Usize link else UScalar.cast .Usize encoded

theorem indexEq (e : Std.U16) (link : Std.U32) :
    decode.name_index e link = ok (index e link) := by
  simp [decode.name_index,decode.SHN_XINDEX,index]
  split <;> rfl

def spec (s : Bytes) : Option Table :=
  let p := field s 40 8
  let n := count s p (field s 60 2)
  let rs := (List.range n).map fun i => row s (p + i * 64)
  pack rs (index (scalar (field s 62 2)) (firstLink rs))

def readCount (s : Bytes) (p n : Nat) : Result Nat := do
  if p = 0 then ok 0
  else if n = 0 then
    let size ← decode.u64_at s (idx (p+32))
    match size with
    | none => fail .panic
    | some x => ok x.val
  else ok n

theorem countEq (s : Bytes) (p n : Nat) (fits : Sections.extent s p n) :
    readCount s p n = ok (count s p n) ∧ p + count s p n * 64 ≤ s.val.length := by
  by_cases z : p = 0
  · simp [readCount,count,z]
  by_cases empty : n = 0
  case neg => simp [Sections.extent,z,empty] at fits; simp [readCount,count,z,empty,fits]
  simp [Sections.extent,z,empty] at fits
  have pos := idxVal (p+32) (by have := s.property; omega)
  obtain ⟨a,run,eq⟩ := read64 s (idx (p+32)) (by rw [pos]; omega)
  simp [readCount,count,run,eq,pos,z,empty,fits]

def read (s : Bytes) : Result (Option Table) := do
  let off ← decode.u64_at s 40#usize
  let num ← decode.u16_at s 60#usize
  let names ← decode.u16_at s 62#usize
  match off,num,names with
  | some p,some n,some encoded =>
    let size ← readCount s p.val n.val
    let rs ← readRows s p.val (List.range size)
    let i ← decode.name_index encoded (firstLink rs)
    ok (pack rs i)
  | _,_,_ => ok none

theorem readEq (s : Bytes) (header : 64 ≤ s.val.length)
    (fits : Sections.extent s (field s 40 8) (field s 60 2)) :
    read s = ok (spec s) := by
  obtain ⟨p,off,po⟩ := read64 s 40#usize (by simp; omega)
  obtain ⟨n,num,nn⟩ := read16 s 60#usize (by simp; omega)
  obtain ⟨x,enc,xx⟩ := read16 s 62#usize (by simp; omega)
  simp at po nn xx
  obtain ⟨run,bound⟩ := countEq _ _ _ fits
  have result := readRowsEq _ _ _ bound (List.range (count s (field s 40 8) (field s 60 2))) (by simp)
  simp [read,off,num,enc,po,nn,run,result,indexEq,spec,← xx,asScalar]

#print axioms rowEq
#print axioms readEq

end Relr.Extracted.Directory
