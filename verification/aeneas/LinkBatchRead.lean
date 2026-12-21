import LinkReferenceMarkers
import LinkReferenceAnonymous
import LinkTargetApplied
import LinkTargetZero

/-! Decode a complete relocation request using Rust's RELA, symbol
and string readers. The caller supplies an offset into an object.
The decoder returns the unmodified Rust row for a no-op.
Slot zero is handled before local keys are allocated. -/
open Aeneas Aeneas.Std Result Relr.Extracted.Reader
open LinkRepair.Extracted LinkReference.Extracted Relr.Elf Relr.Elf.Objects
open LinkLayout LinkObjects LinkPlan LinkResolve LinkReference.Binding

namespace LinkReference.Batch
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

structure Action where
  row : Raw
  kind : Kind
  symbol : Option Nat
  weak : Bool

def Action.denotes (x : Action) (a : Site) :=
  x.kind = a.kind ∧ x.kind ≠ .literal ∧ x.row.kind = code x.kind ∧
  x.row.offset.val = a.offset ∧ x.row.addend.val = a.addend ∧
  x.symbol = a.key ∧ x.weak = a.weakUndef

def object (b : ByteArray) (h : b.size ≤ Std.Usize.max) : Bytes :=
  table b ⟨0,0,0,0,b.size,0,0,0⟩ h

noncomputable def decode (idx : Nat) (b : ByteArray) (f : FileInfo)
    (size : b.size ≤ Std.Usize.max) (pos : Nat) : Result (Option (Raw ⊕ Action)) := do
  if fits : pos ≤ Std.Usize.max then
    let raw ← bald_elf_replace_elf.Rela.impl.read (object b size)
      (Std.Usize.ofNatCore pos (by scalar_tac))
    match raw with
    | none => ok none
    | some r =>
      if r.kind.val = 0 then
        ok (some (.inl r))
      else match kindOf r.kind.val with
      | .error _ => ok none
      | .ok k =>
        if r.sym.val = 0 then ok (some (.inr ⟨r,k,none,false⟩))
        else
          let sym ← rowAt b f r.sym.val
          match sym with
          | none => ok none
          | some (s,spelling) =>
            let nm := spelling.val.map UScalar.val
            let id := if (bindOf s).val = 0 then localKey idx r.sym.val else key nm
            let weak := (bindOf s).val == 2 && s.shndx.val == 0 && LinkReserved.ordinary nm
            ok (some (.inr ⟨r,k,some id,weak⟩))
  else fail .maximumSizeExceeded

private theorem ordinary {n : Nat} {k : Kind} (decoded : kindOf n = .ok k) :
    kindOf (code k).val = .ok k ∧ k ≠ .literal := by
  unfold kindOf at decoded
  split at decoded <;> cases decoded <;> decide

private theorem rawFields {b f sec pos} (size : b.size ≤ Std.Usize.max)
    (valid : Rela b f sec pos) (fits : pos ≤ Std.Usize.max) :
    ∃ r : Raw, bald_elf_replace_elf.Rela.impl.read (object b size)
      (Std.Usize.ofNatCore pos (by scalar_tac)) = ok (some r) ∧
      r.sym.val = number b (pos+12) 4 ∧ r.kind = scalar (number b (pos+8) 4) ∧
      r.offset.val = number b pos 8 ∧ r.addend.val = signed64 (number b (pos+16) 8) := by
  let t : Section := ⟨0,0,0,0,b.size,0,0,0⟩
  have room := valid.1
  let off := Std.Usize.ofNatCore pos (by scalar_tac)
  have atPos : off.val = pos := by simp [off]
  obtain ⟨run,sym,ty,offset,add⟩ :=
    row_values (b := b) (t := t) (limit := size) (off := off) (by rw [atPos];exact room)
  simp only [show t.start = 0 from rfl,Nat.zero_add,atPos] at sym ty offset add
  let r := rowValues (object b size) off.val
  change bald_elf_replace_elf.Rela.impl.read (object b size) off = ok (some r) at run
  exact ⟨r,run,sym,ty,offset,add⟩

/-- Count physical rows. Only a present symbol table has a null slot. -/
def count (f : FileInfo) := min Std.Usize.max f.symbols.size

def symbolAt (idx : Nat) (f : FileInfo) (n : Nat) : Option Nat × Bool :=
  if n = 0 then (none,false) else
    match f.symbols[n]? with
    | none => (none,false)
    | some s =>
      let m := markerRef idx n s
      (some m.key,m.weak)

def Action.indexed (x : Action) (idx : Nat) (f : FileInfo) :=
  x.row.sym.val < count f ∧
    symbolAt idx f x.row.sym.val = (x.symbol,x.weak)

theorem decoded {idx b f sec id pos a} (size : b.size ≤ Std.Usize.max)
    (file : readInfoAs 8 1 b = .ok f) (valid : Rela b f sec pos)
    (nonempty : 0 < f.symbols.size) (entry : Record idx b f id pos a) :
    ∃ x, decode idx b f size pos = ok (some (.inr x)) ∧ x.denotes a ∧ x.indexed idx f := by
  have fits : pos ≤ Std.Usize.max := by have room := valid.1; omega
  obtain ⟨r,run,sym,ty,offset,add⟩ := rawFields size valid fits
  have kind : kindOf (number b (pos+8) 4) = .ok a.kind := by
    rcases entry with ⟨_,_,_,h,_⟩ | ⟨_,_,_,_,_,h,_⟩ <;> exact h
  have tag : r.kind = code a.kind := ty.trans (decode_code kind).symm
  obtain ⟨get,real⟩ := ordinary kind
  rw [decode,dite_eq_left fits,run,bind_ok]
  have nz : (code a.kind).val ≠ 0 := by
    intro z
    rw [z] at get
    contradiction
  simp only [tag,nz,ite_false,get]
  rcases entry with ⟨nil,_,loc,_,nm,v,w⟩ | ⟨nonzero,y,slot,_,loc,_,nm,v,w⟩
  · have z : r.sym.val = 0 := sym.trans nil
    have positive : 0 < Std.Usize.max := by scalar_tac
    refine ⟨⟨r,a.kind,none,false⟩,by simp [z],
      ⟨rfl,real,tag,offset.trans loc.symm,add.trans v.symm,nm.symm,w.symm⟩,?_,?_⟩
    · change r.sym.val < count f
      rw [z,count]
      omega
    · simp [symbolAt,z]
  · have eq : r.sym.val = number b (pos+12) 4 := sym
    obtain ⟨s,spelling,read,same⟩ := read_row size (tables file) slot
    refine ⟨⟨r,a.kind,a.key,a.weakUndef⟩,?_,
      ⟨rfl,real,tag,offset.trans loc.symm,add.trans v.symm,rfl,rfl⟩,?_,?_⟩
    · simp only [eq,ite_eq_right nonzero,read.rowAt_ok,bind_ok,same.spelling,same.header.1,
        same.sect,nm,w,weakZero]
    · change r.sym.val < count f
      obtain ⟨_,_,_,st,_,_,_,_,limit,_,_,_,total,_⟩ := tables file
      obtain ⟨valid,_⟩ := Array.getElem?_eq_some_iff.mp slot
      have small : f.symbols.size ≤ Std.Usize.max := by omega
      rw [eq,count]
      exact Nat.lt_min.mpr ⟨Nat.lt_of_lt_of_le valid small, valid⟩
    · simp [symbolAt,eq,nonzero,slot,markerRef,nm,w]

theorem noop_read {idx b f sec pos} (size : b.size ≤ Std.Usize.max)
    (valid : Rela b f sec pos) (ignored : skipRow b sec pos = true) :
    ∃ r, decode idx b f size pos = ok (some (.inl r)) ∧ r.kind.val = 0 ∧
      r.sym.val = number b (pos+12) 4 ∧ r.offset.val ≤ sec.size ∧ r.addend.val = signed64 (number b (pos+16) 8) := by
  have fits : pos ≤ Std.Usize.max := by have room := valid.1; omega
  obtain ⟨r,run,sym,ty,offset,add⟩ := rawFields size valid fits
  simp only [skipRow,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ignored
  obtain ⟨tag,limit⟩ := ignored
  rw [tag] at ty
  have nop : r.kind.val = 0 := congrArg UScalar.val ty
  refine ⟨r,?_,nop,sym,offset.trans_le limit,add⟩
  rw [decode,dite_eq_left fits,run,bind_ok]
  simp [nop]

/-- Recover a GC dependency from a zero-width row using the translated
symbol and string readers. No target is needed by the writer. -/
noncomputable def dependency (idx : Nat) (b : ByteArray) (f : FileInfo) (r : Raw) :
    Result (Option Ref) := do
  if r.sym.val = 0 then ok none
  else
    let sym ← rowAt b f r.sym.val
    match sym with
    | none => ok none
    | some (s,spelling) =>
      let nm := spelling.val.map UScalar.val
      let id := if (bindOf s).val = 0 then localKey idx r.sym.val else key nm
      let weak := (bindOf s).val == 2 && s.shndx.val == 0 && LinkReserved.ordinary nm
      ok (some ⟨id,weak⟩)

theorem marker_read {idx b f sec pos sym m} (size : b.size ≤ Std.Usize.max)
    (file : readInfoAs 8 1 b = .ok f) (row : Marker idx b f sec pos sym m) :
    ∃ r, decode idx b f size pos = ok (some (.inl r)) ∧ r.kind.val = 0 ∧
      r.offset.val ≤ sec.size ∧ dependency idx b f r = ok (some m) := by
  obtain ⟨valid,tag,limit,nz,slot,rfl⟩ := row
  obtain ⟨r,run,kind,index,within,_⟩ := noop_read (idx := idx) size valid
    (by simp [skipRow,tag,limit])
  obtain ⟨s,spelling,read,same⟩ := read_row size (tables file) slot
  refine ⟨r,run,kind,within,?_⟩
  simp only [dependency,index,ite_eq_right nz,read.rowAt_ok,bind_ok,same.spelling,
    same.header.1,same.sect,markerRef,weakZero]

end LinkReference.Batch
