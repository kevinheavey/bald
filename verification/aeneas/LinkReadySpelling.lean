import LinkReadyBorrow

/-! Read the symbol at the absolute ELF index carried through scatter.
A zero-length occurrence uses the empty slice, including when its
original string-table offset was nonzero. -/
open Aeneas Aeneas.Std Result Relr.Extracted.Reader
open LinkLayout LinkObjects LinkPlan Relr.Elf Relr.Elf.Objects
namespace LinkReference.Batch
set_option maxHeartbeats 3700000
set_option maxRecDepth 8192

def symbolName (b : ByteArray) (f : FileInfo) (pos : Std.U32) (len : Std.Usize) :
    Result Binding.Bytes := do
  if len.val = 0 then ok (.from [] (by simp))
  else
    match f.sections[f.table]? with
    | none => fail .arrayOutOfBounds
    | some st =>
      match f.sections[st.link]? with
      | none => fail .arrayOutOfBounds
      | some strings =>
        if h : st.size ≤ Std.Usize.max ∧ strings.size ≤ Std.Usize.max ∧ pos.val*24 ≤ Std.Usize.max then
          let sym ← bald_elf_replace_elf.Symbol.impl.read (Binding.table b st h.1)
            (Keys.hostIndex (pos.val*24))
          match sym with
          | none => fail .arrayOutOfBounds
          | some s => borrow (Binding.table b strings h.2.1) s.name len
        else fail .integerOverflow

variable {b : ByteArray} {f : FileInfo} {pos : Std.U32} {len : Std.Usize} {sym : Objects.Symbol}

theorem symbol_name (size : b.size ≤ Std.Usize.max) (read : readInfoAs 8 1 b = .ok f)
    (slot : f.symbols[pos.val]? = some sym) (length : len.val = sym.name.length) :
    ∃ key, symbolName b f pos len = ok key ∧ key.val.map UScalar.val = sym.name := by
  by_cases zero : len.val = 0
  · rw [symbolName,ite_eq_left zero]
    exact ⟨_,rfl,(List.length_eq_zero_iff.mp (length.symm.trans zero)).symm⟩
  obtain ⟨st,strings,get,_,extent,lookup,_,row,_⟩ := (tables read).symbol slot
  obtain ⟨limit,spell,_⟩ := row
  have ends := spell.1
  have h : st.size ≤ Std.Usize.max ∧ strings.size ≤ Std.Usize.max ∧
      pos.val*24 ≤ Std.Usize.max := by omega
  have idx := Keys.host_index h.2.2
  obtain ⟨x,call,fields⟩ := Binding.symbol_read (Binding.table b st h.1)
    (Keys.hostIndex (pos.val*24)) (by rw [idx,Binding.table_length]; omega)
  have nm := fields.1
  rw [idx,Binding.table_word (by omega)] at nm
  change x.name.val = _ at nm
  rw [← nm] at spell
  obtain ⟨key,sub,bytes,_⟩ := borrowed (h := h.2.1) spell length
  refine ⟨key,?_,bytes⟩
  simp only [symbolName,ite_eq_right zero,get,lookup,dite_eq_left h,call,bind_ok,sub]

end LinkReference.Batch
