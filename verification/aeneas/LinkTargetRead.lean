import RelrInput
import SymbolInput.Funs
import LinkTarget

/-! Translate Symbol::read from the replacement linker. Recover all six
ELF64 symbol fields from a 24-byte row at an arbitrary offset. -/
open Aeneas Aeneas.Std Result
open Relr.Extracted.Reader
namespace LinkReference.Binding
open bald_elf_replace_elf
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private theorem read16 (s : Slice Std.U8) (pos : Std.Usize)
    (fits : pos.val + 2 ≤ s.val.length) :
    ∃ a, u16_at s pos = ok (some a) ∧ a.val = field s pos.val 2 := by
  obtain ⟨stop, b, a, add, get, conv, bytes⟩ := getField s pos 2#usize (by simpa using fits)
  refine ⟨core.num.U16.from_le_bytes a, ?_, ?_⟩
  · simp [u16_at, lift, core.option.Try.branch, add, get, conv, core.result.Result.ok]
  · change ((BitVec.fromLEBytes (a.val.map Std.U8.bv)).cast (by simp)).toNat = _
    rw [BitVec.toNat_cast]
    exact bytes

private theorem read32 (s : Slice Std.U8) (pos : Std.Usize)
    (fits : pos.val + 4 ≤ s.val.length) :
    ∃ a, u32_at s pos = ok (some a) ∧ a.val = field s pos.val 4 := by
  obtain ⟨stop, b, a, add, get, conv, bytes⟩ := getField s pos 4#usize (by simpa using fits)
  refine ⟨core.num.U32.from_le_bytes a, ?_, ?_⟩
  · simp [u32_at, lift, core.option.Try.branch, add, get, conv, core.result.Result.ok]
  · change ((BitVec.fromLEBytes (a.val.map Std.U8.bv)).cast (by simp)).toNat = _
    rw [BitVec.toNat_cast]
    exact bytes

private theorem read64 (s : Slice Std.U8) (pos : Std.Usize)
    (fits : pos.val + 8 ≤ s.val.length) :
    ∃ a, u64_at s pos = ok (some a) ∧ a.val = field s pos.val 8 := by
  obtain ⟨stop, b, a, add, get, conv, bytes⟩ := getField s pos 8#usize (by simpa using fits)
  refine ⟨core.num.U64.from_le_bytes a, ?_, ?_⟩
  · simp [u64_at, lift, core.option.Try.branch, add, get, conv, core.result.Result.ok]
  · change ((BitVec.fromLEBytes (a.val.map Std.U8.bv)).cast (by simp)).toNat = _
    rw [BitVec.toNat_cast]
    exact bytes

private theorem read8 (s : Slice Std.U8) (pos : Std.Usize) (fits : pos.val < s.val.length) :
    ∃ a, core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U8)
      s pos = ok (some a) ∧ a.val = field s pos.val 1 := by
  refine ⟨s.val[pos.val],?_,?_⟩
  · simp [core.slice.Slice.get,core.slice.index.Usize.get,Slice.getElem?_Usize_eq,fits]
  · have one : (s.val.drop pos.val).take 1 = [s.val[pos.val]] := by
      apply List.ext_getElem (by simp; omega)
      intro i hi _
      have : i = 0 := by simp at hi; omega
      simp [this]
    simp [field,one,Relr.value]

/-- Copy a symbol between the two independently translated crates. -/
def importSymbol (s : bald_elf_replace_elf.Symbol) : Sym :=
  ⟨s.name,s.info,s.other,s.shndx,s.value,s.size⟩

def Fields (data : Bytes) (pos : Nat) (s : Sym) : Prop :=
  s.name.val = field data pos 4 ∧ s.info.val = field data (pos+4) 1 ∧
  s.other.val = field data (pos+5) 1 ∧ s.shndx.val = field data (pos+6) 2 ∧
  s.value.val = field data (pos+8) 8 ∧ s.size.val = field data (pos+16) 8

theorem symbol_read (data : Bytes) (pos : Std.Usize) (fits : pos.val + 24 ≤ data.val.length) :
    ∃ x, bald_elf_replace_elf.Symbol.impl.read data pos = ok (some x) ∧
      Fields data pos.val (importSymbol x) := by
  have bound := data.property
  obtain ⟨nm,r0,v0⟩ := read32 data pos (by omega)
  obtain ⟨a4,b4⟩ := plusSize pos 4#usize (by simp; omega)
  obtain ⟨x4,r4,v4⟩ := read8 data (pos.wrapping_add 4#usize) (by simp [b4]; omega)
  obtain ⟨a5,b5⟩ := plusSize pos 5#usize (by simp; omega)
  obtain ⟨x5,r5,v5⟩ := read8 data (pos.wrapping_add 5#usize) (by simp [b5]; omega)
  obtain ⟨a6,b6⟩ := plusSize pos 6#usize (by simp; omega)
  obtain ⟨x6,r6,v6⟩ := read16 data (pos.wrapping_add 6#usize) (by simp [b6]; omega)
  obtain ⟨a8,b8⟩ := plusSize pos 8#usize (by simp; omega)
  obtain ⟨x8,r8,v8⟩ := read64 data (pos.wrapping_add 8#usize) (by simp [b8]; omega)
  obtain ⟨a16,b16⟩ := plusSize pos 16#usize (by simp; omega)
  obtain ⟨x16,r16,v16⟩ := read64 data (pos.wrapping_add 16#usize) (by simp [b16]; omega)
  refine ⟨⟨nm,x4,x5,core.convert.num.FromU32U16.from x6,x8,x16⟩,?_,?_⟩
  · simp [bald_elf_replace_elf.Symbol.impl.read,r0,a4,r4,a5,r5,a6,r6,a8,r8,a16,r16,
      core.option.Try.branch,lift]
  · have ext : (core.convert.num.FromU32U16.from x6).val = x6.val := by
      simp [core.convert.num.FromU32U16.from]
      change (x6.bv.setWidth 32).toNat = x6.bv.toNat
      rw [BitVec.toNat_setWidth_of_le (by decide)]
    simp [Fields,importSymbol,ext,v0,v4,v5,v6,v8,v16,b4,b5,b6,b8,b16]

end LinkReference.Binding
