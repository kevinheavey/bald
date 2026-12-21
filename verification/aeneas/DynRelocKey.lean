import DynOrderWords
import DynOrderMir

/-! Aeneas selected the production closure, including both field loads
and the optional symbol lookup. Keep the full key here. The sorter's
separate switch controls which fields are used. -/
open Aeneas Aeneas.Std Result bald_output_reloc_order
namespace Relr.Dynamic.Order.Extracted
set_option maxHeartbeats 3000000

variable {N : Std.Usize}

abbrev Sym := bald_elf_abi.Sym
abbrev Policy := bald_output_reloc_order.Order

def symbolView (s : Sym) := (s.st_info.val &&& 15, s.st_shndx.val)

def isResolver (syms : Slice Sym) (symbol : Nat) : Bool :=
  (syms.val.map symbolView)[symbol]?.any fun s => Mir.ifunc s.1 s.2

abbrev defined (t : LayoutOf N) :=
  records.closure.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared7SymBool false t

theorem isDefined (t : LayoutOf N) (s : Sym) :
    (defined t).call_once () s = ok (Mir.ifunc (s.st_info.val &&& 15) s.st_shndx.val) := by
  simp [records.closure.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared7SymBool.call_once,
    bald_elf_abi.Sym.sym_type, bald_elf_types.STT_GNU_IFUNC, bald_elf_types.SHN_UNDEF,
    Mir.ifunc,UScalar.eq_equiv]
  split <;> simp_all
  apply Bool.eq_iff_iff.mpr
  simp [UScalar.eq_equiv]

theorem classify (t : LayoutOf N) (syms : Slice Sym) (n : Nat) :
    core.option.Option.is_some_and (defined t) syms.val[n]? () = ok (isResolver syms n) := by
  simp only [isResolver,List.getElem?_map]
  cases syms.val[n]? with
  | none => rfl
  | some s => exact isDefined t s

def fields (c : Policy) (width info offset : Nat) : Nat × Nat × Nat :=
  let (sym,k) := Mir.parts width info
  (Mir.category k c.relative.val c.irelative.val c.auth_irelative.val c.lld
    (isResolver c.symbols sym),sym,offset)

abbrev keyCall (t : LayoutOf N) (c : Policy) :=
  records.closure.Insts.CoreOpsFunctionFnTupleShared6ArrayU8NTupleCategoryU64U64.call false t c

def observe (p : Category × Std.U64 × Std.U64) :=
  (p.1.read_discriminant.val,p.2.1.val,p.2.2.val)

theorem narrow (i : Std.U64) :
    ((UScalar.cast .U32 i) &&& 255#u32).val = i.val % 256 := by
  change ((UScalar.cast .U32 i).val &&& (2^8-1)) = _
  rw [Nat.and_two_pow_sub_one_eq_mod, UScalar.cast_val_eq, Nat.mod_mod_of_dvd _ (by decide)]

theorem small (t : LayoutOf N) (c : Policy) (a : Std.Array Std.U8 N)
    (width : t.WIDTH = ok 4#usize) (fit : 8 ≤ N.val) :
    (do let k ← keyCall t c a
        ok (observe k)) = ok (fields c 4 (word a 4 4) (word a 0 4)) := by
  obtain ⟨off,h0,v0,_⟩ := load32 t a 0#usize (by simp;omega)
  obtain ⟨info,h1,v1,bound⟩ := load32 t a 4#usize (by simpa using fit)
  let sym : Std.U64 := ⟨info.bv.ushiftRight 8⟩
  have shift : info >>> 8#i32 = ok sym := rfl
  have high : sym.val = info.val / 2^8 := by
    change (info.bv >>> 8).toNat = _
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    rfl
  have idx : (UScalar.cast .Usize sym).val = sym.val := by
    rw [UScalar.cast_val_eq,Nat.mod_eq_of_lt]
    change sym.val < 2^System.Platform.numBits
    rcases System.Platform.numBits_eq with he|he <;> rw [he] <;> omega
  unfold load at h0 h1
  simp only [keyCall,
    records.closure.Insts.CoreOpsFunctionFnTupleShared6ArrayU8NTupleCategoryU64U64.call,
    width,bind_ok,h0,h1,ite_true,shift,lift,core.slice.Slice.get,
    core.slice.index.Usize.get,Slice.getElem?_Usize_eq,
    classify,fields,Mir.parts,Mir.category,UScalar.eq_equiv]
  simp [-UScalar.val_and, -UScalar.cast_val_eq, idx, narrow, high, v1]
  change off.val = word a 0 4 at v0
  split_ifs <;> simp_all [observe,Category.read_discriminant]

theorem wide (t : LayoutOf N) (c : Policy) (a : Std.Array Std.U8 N)
    (width : t.WIDTH = ok 8#usize) (fit : 16 ≤ N.val) :
    (do let k ← keyCall t c a
        ok (observe k)) = ok (fields c 8 (word a 8 8) (word a 0 8)) := by
  obtain ⟨off,h0,v0⟩ := load64 t a 0#usize (by simp;omega)
  obtain ⟨info,h1,v1⟩ := load64 t a 8#usize (by simpa using fit)
  let sym : Std.U64 := ⟨info.bv.ushiftRight 32⟩
  have shift : info >>> 32#i32 = ok sym := rfl
  have high : sym.val = info.val / 2^32 := by
    change (info.bv >>> 32).toNat = _
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    rfl
  have bound : info.val < 2^64 := info.bv.isLt
  have idx : (UScalar.cast .Usize sym).val = sym.val := by
    rw [UScalar.cast_val_eq,Nat.mod_eq_of_lt]
    change sym.val < 2^System.Platform.numBits
    rcases System.Platform.numBits_eq with he|he <;> rw [he] <;> omega
  unfold load at h0 h1
  simp only [keyCall,
    records.closure.Insts.CoreOpsFunctionFnTupleShared6ArrayU8NTupleCategoryU64U64.call,
    width,bind_ok,h0,h1,shift,lift,core.slice.Slice.get,
    core.slice.index.Usize.get,Slice.getElem?_Usize_eq,
    classify,fields,Mir.parts,Mir.category,UScalar.eq_equiv]
  simp [-UScalar.cast_val_eq, idx, high, v1]
  simp only [UScalar.cast_val_eq]
  change off.val = word a 0 8 at v0
  split_ifs <;> simp_all [observe,Category.read_discriminant]

/-- All four production layouts meet one of these two size bounds.
The byte expressions are the ones used in DynOrder.stage_fields. -/
theorem staged (t : LayoutOf N) (c : Policy) (a : Std.Array Std.U8 N)
    (w : Std.Usize) (width : t.WIDTH = ok w)
    (layout : (w = 4#usize ∧ 8 ≤ N.val) ∨ (w = 8#usize ∧ 16 ≤ N.val)) :
    let bs := a.val.map UScalar.val
    (do let k ← keyCall t c a
        ok (observe k)) =
      ok (Mir.full c.relative.val c.irelative.val c.auth_irelative.val c.lld
        (c.symbols.val.map symbolView) w.val
        (value ((bs.drop w.val).take w.val)) (value (bs.take w.val))) := by
  dsimp only
  rcases layout with ⟨rfl,fit⟩|⟨rfl,fit⟩
  · rw [small t c a width fit]
    simp [word]
    rfl
  · rw [wide t c a width fit]
    simp [word]
    rfl

#print axioms staged
#print axioms isDefined
#print axioms classify
#print axioms narrow
#print axioms small
#print axioms wide

end Relr.Dynamic.Order.Extracted
