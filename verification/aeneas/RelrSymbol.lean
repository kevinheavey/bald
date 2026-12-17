import RelrHashTable

/-! ELF64 dynamic symbols. Read all six fields of a complete record,
then resolve SHN_XINDEX with the word at the same symbol index. -/
open Aeneas Aeneas.Std Result bald_elf_relr
namespace Relr.Extracted.Changes.Dynsym
open decode Names Reader InPlace Edit

structure Table where
  data : Text
  extended : Option Text

def raw (s : Text) (p : Nat) : decode.Symbol :=
  ⟨scalar (field s p 4), s.val[p+4]?.getD 0#u8, s.val[p+5]?.getD 0#u8,
    scalar (field s (p+6) 2), scalar (field s (p+8) 8), scalar (field s (p+16) 8)⟩

private theorem widen (x : Std.U16) :
    core.convert.num.FromU32U16.from x = scalar x.val := by
  change UScalar.cast .U32 x = _
  rw [UScalar.cast, scalar, UScalar.val, BitVec.ofNat_toNat]

-- The checked build needs the proofs that the field offsets fit.
set_option linter.unusedSimpArgs false in
theorem readEq (s : Text) (p : Std.Usize) (fits : p.val + 24 ≤ s.val.length) :
    decode.Symbol.read s p = ok (some (raw s p.val)) := by
  have bound := s.property
  obtain ⟨x,r,v⟩ := read32 s p (by omega)
  obtain ⟨a4,b4⟩ := plusSize p 4#usize (by simp; omega)
  obtain ⟨a5,b5⟩ := plusSize p 5#usize (by simp; omega)
  obtain ⟨a6,b6⟩ := plusSize p 6#usize (by simp; omega)
  obtain ⟨a8,b8⟩ := plusSize p 8#usize (by simp; omega)
  obtain ⟨a16,b16⟩ := plusSize p 16#usize (by simp; omega)
  obtain ⟨x6,r6,v6⟩ := read16 s (p.wrapping_add 6#usize) (by simp [b6]; omega)
  obtain ⟨x8,r8,v8⟩ := read64 s (p.wrapping_add 8#usize) (by simp [b8]; omega)
  obtain ⟨x16,r16,v16⟩ := read64 s (p.wrapping_add 16#usize) (by simp [b16]; omega)
  simp [b6] at v6
  simp [b8] at v8
  simp [b16] at v16
  have f4 : p.val + 4 < s.val.length := by omega
  have f5 : p.val + 5 < s.val.length := by omega
  simp [decode.Symbol.read,raw,core.option.Try.branch,lift,core.slice.Slice.get,
    a4,a5,a6,a8,a16,b4,b5,List.getElem?_eq_getElem f4,List.getElem?_eq_getElem f5,
    r,r6,r8,r16,← v,← v6,← v8,← v16,asScalar,widen]

def count (t : Table) := t.data.val.length / 24

theorem countEq (t : Table) : symbol_count t.data = ok (idx (count t)) := by
  obtain ⟨x,run,val⟩ := UScalar.div_spec t.data.len (y := 24#usize) (by simp)
  have eq : x.val = count t := by simpa [count] using val
  simp only [symbol_count,SYMBOL_SIZE,run,← eq,idx,asScalar]

def entry (t : Table) (i : Nat) : Option decode.Symbol := do
  let sym := raw t.data (i * 24)
  if sym.shndx = 65535#u32 then
    let ext ← t.extended
    let sh ← Gnu.word ext (i * 4)
    some { sym with shndx := sh }
  else some sym

set_option linter.unusedSimpArgs false in
theorem atEq (t : Table) (i : Std.Usize) (h : i.val < count t) :
    symbol_at t.data t.extended i = ok (entry t i.val) := by
  unfold count at h
  have bound := t.data.property
  obtain ⟨a, b⟩ := timesSize i 24#usize (by simp; omega)
  obtain ⟨c, d⟩ := timesSize i 4#usize (by simp; omega)
  have row := readEq t.data (i.wrapping_mul 24#usize) (by simp [b]; omega)
  have sentinel : core.convert.num.FromU32U16.from SHN_XINDEX = 65535#u32 := by
    rw [SHN_XINDEX]; rfl
  simp [symbol_at,entry,SYMBOL_SIZE,lift,a,row,b,core.option.Try.branch,sentinel]
  split
  · cases t.extended with
    | none => simp [core.option.FromResidual.from_residual]
    | some ext =>
      simp [c,Gnu.wordEq,d]
      cases Gnu.word ext (i.val * 4) <;> simp [core.option.FromResidual.from_residual]
  · rfl

#print axioms readEq
#print axioms atEq

end Relr.Extracted.Changes.Dynsym
