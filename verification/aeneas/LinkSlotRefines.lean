import LinkCompactPlacement
import LinkSlotMask

/-! Read a global winner from the resolution context and compute both the
address and the per-symbol flag byte for an ordinary static reference. -/
open Aeneas Aeneas.Std Result
open Slots Slots.bald_input_types Slots.bald_resolve_types
namespace LinkReference.Slots
set_option maxRecDepth 16384
set_option maxHeartbeats 18000000

variable {c : FileSymbolContext} {g : Global} {id : GlobalId} {v : Std.U64}
  {f i : Std.Usize} {obj : ObjectFile} {ty : Std.U8}

structure Live (c : FileSymbolContext) (id : GlobalId) (g : Global) (v : Std.U64) : Prop where
  kept : swept c id = false
  symbol : c.resolution.globals.val[(index id).val]? = some g
  address : c.resolution.values.val[(index id).val]?.getD 0#u64 = v
  resolved : g.def ≠ .DeferredUndef

theorem zeroMul (x : Std.U8) : (0#u8 * x : Result Std.U8) = ok 0#u8 := by
  change UScalar.tryMk .U8 (0 * x.val) = _
  rw [Nat.zero_mul]
  rfl

theorem wideBit : (1#u8 * 32#u8 : Result Std.U8) = ok 32#u8 := by
  change UScalar.tryMk .U8 (1 * 32) = _
  rfl

/-- The checked product supplies the exact bit vector returned by
the wrapping instruction. Use both equations for flag computations. -/
theorem flagProducts {x y z : Std.U8} (h : (x * y : Result Std.U8) = ok z) :
    (x * y : Result Std.U8) = ok z ∧ Std.U8.wrapping_mul x y = z := by
  have bits := UScalar.mul_equiv x y
  change UScalar.mul x y = ok z at h
  rw [h] at bits
  exact ⟨h,(UScalar.eq_equiv_bv_eq _ _).mpr bits.2.2.symm⟩

private theorem zeroProducts (x : Std.U8) :
    (0#u8 * x : Result Std.U8) = ok 0#u8 ∧ Std.U8.wrapping_mul 0#u8 x = 0#u8 := flagProducts (zeroMul x)

private theorem discardBit :
    (1#u8 * 2#u8 : Result Std.U8) = ok 2#u8 ∧ Std.U8.wrapping_mul 1#u8 2#u8 = 2#u8 :=
  flagProducts (show (1#u8 * 2#u8 : Result Std.U8) = ok 2#u8 by rfl)

/-- A real input symbol with no backing section cannot have been
discarded by placement. In particular this holds for SHN_ABS. -/
theorem noSection {s : Slots.bald_elf_abi.Sym} (read : obj.symbols.val[i.val]? = some s)
    (reserved : s.st_shndx = 0#u16 ∨ s.st_shndx = 65521#u16) :
    ObjectFile.impl.sym_real_section obj i = ok none := by
  rcases reserved with h | h <;>
    simp [ObjectFile.impl.sym_real_section,Slice.index_usize,read,h,bald_elf_types.SHN_UNDEF,
      bald_elf_types.SHN_LORESERVE,bald_elf_types.SHN_XINDEX]

theorem smallLimit : symbol_flags.SMALL_ADDRESS_LIMIT = ok 0x7f000000#u64 := by
  rw [symbol_flags.SMALL_ADDRESS_LIMIT,
    show 1#u64 <<< 31#i32 = ok 0x80000000#u64 by rfl,bind_ok,
    show 16#u64 <<< 20#i32 = ok 0x1000000#u64 by rfl,bind_ok]
  rfl

/-- A swept target is immediately marked discarded. No symbol or value
lookup, and no type check, is required. -/
theorem discarded (wide : Bool) (dead : swept c id = true) :
    global_slot wide false c (f,obj) i id (ty,false) = ok (0#u64,2#u8) := by
  obtain ⟨q,div,val⟩ := UScalar.div_spec (index id) (y := 64#usize) (by decide)
  simp only [global_slot,GlobalId.impl.index,show UScalar.cast .Usize id = index id from rfl,
    bind_ok,div,alloc.vec.Vec.deref,core.slice.Slice.get,Slice.getElem?_Usize_eq,Slice.from_val,
    mask wide c id q val,dead,ite_true, Bool.false_eq_true,ite_false]
  cases wide <;> simp [lift,core.convert.num.FromU8Bool.from,symbol_flags.MERGE,symbol_flags.WIDE_ADDRESS,
    symbol_flags.DISCARDED,symbol_flags.TLS,zeroProducts,SymbolValue.impl.ZERO,SymbolValue.impl.resolved_value,
    smallLimit,discardBit]

/-- Modes for which no TLS or fragment lookup is needed. A zero-valued
weak import checks the use-site placement. A zero-valued section
definition checks the winning file instead. -/
inductive Static (c : FileSymbolContext) (obj : ObjectFile) (f i : Std.Usize) : Definition → Std.U64 → Std.U8 → Prop
  | placed {d v} : v ≠ 0#u64 → Static c obj f i d v 0#u8
  | absolute (v sz ty flag) : Static c obj f i (.Absolute v sz ty flag) 0#u64 0#u8
  | common (sz align) : Static c obj f i (.Common sz align) 0#u64 0#u8
  | linker : Static c obj f i .LinkerDefined 0#u64 0#u8
  | winner {d : InputSymbolId} {o : ObjectFile} :
      c.files.val[(UScalar.cast .Usize d.file).val]? = some o →
      ObjectFile.impl.sym_real_section o (UScalar.cast .Usize d.sym) = ok none →
      Static c obj f i (.Section d) 0#u64 0#u8
  | placedZero {d : InputSymbolId} {dropped : Bool} :
      discarded_global c obj f i (.Section d) = ok dropped →
      Static c obj f i (.Section d) 0#u64 (if dropped then 2#u8 else 0#u8)
  | weakZero {dropped : Bool} :
      discarded_global c obj f i .WeakUndef = ok dropped →
      Static c obj f i .WeakUndef 0#u64 (if dropped then 66#u8 else 64#u8)

theorem Static.weak (no : ObjectFile.impl.sym_real_section obj i = ok none) :
    Static c obj f i .WeakUndef 0#u64 64#u8 :=
  .weakZero (dropped := false) (by simp [discarded_global,no])

/-- The x86-64 wide-address bit is possible only for a nonzero
value. Such an ordinary static symbol has no other flag set. -/
def wideFlag (wide : Bool) (v : Std.U64) (base : Std.U8) :=
  if wide ∧ 0x7f000000 ≤ v.val then 32#u8 else base

theorem assign (wide : Bool) {flags : Std.U8} (live : Live c id g v) (plain : ty ≠ 6#u8)
    (normal : Static c obj f i g.def v flags) :
    global_slot wide false c (f,obj) i id (ty,false) = ok (v,wideFlag wide v flags) := by
  obtain ⟨q,div,val⟩ := UScalar.div_spec (index id) (y := 64#usize) (by decide)
  simp only [global_slot,GlobalId.impl.index, show UScalar.cast .Usize id = index id from rfl,
    bind_ok,div,alloc.vec.Vec.deref,core.slice.Slice.get,Slice.getElem?_Usize_eq,Slice.from_val,
    mask wide c id q val,live.kept,
    bald_elf_types.STT_TLS,get,live.address,SymbolValue.impl.resolved_value]
  have hit : c.resolution.globals.val[id.val]? = some g := by simpa [index] using live.symbol
  simp [plain,alloc.vec.Vec.index_usize,hit,value live.resolved,lift,
    core.convert.num.FromU8Bool.from, symbol_flags.MERGE, symbol_flags.WIDE_ADDRESS,
    symbol_flags.DISCARDED,symbol_flags.TLS,zeroProducts,smallLimit,wideFlag]
  generalize eq : g.def = d at normal ⊢
  cases normal with
  | placed nz =>
    have pos : v.val ≠ 0 := by scalar_tac
    cases wide <;> simp [pos,zeroProducts]
    split
    · simp [flagProducts wideBit]
    · simp [zeroProducts]
  | absolute | common | linker => cases wide <;> simp [discarded_global,zeroProducts]
  | winner hit no =>
    simp at hit
    cases wide <;> simp [discarded_global,FileId.impl.index,SymbolId.impl.index,Slice.index_usize,hit,no,
      zeroProducts]
  | @placedZero _ dropped checked | @weakZero dropped checked =>
    cases wide <;> cases dropped <;> simp [checked,zeroProducts,discardBit,symbol_flags.UNBOUND_IMPORT] <;> decide

open Slots.bald_layout_placement

/-- A zero-valued winner is discarded exactly when its defining (file,
section) has a dropped placement. Neither the referring object's placement
nor a missing entry in the defining file's section array implies this. -/
theorem placement {d : InputSymbolId} {o : ObjectFile} {s : SectionId} {row : Slice Placement}
    (file : c.files.val[(index d.file).val]? = some o)
    (sect : ObjectFile.impl.sym_real_section o (index d.sym) = ok (some s))
    (table : c.layout.sections.placements.val[(index d.file).val]? = some (Placements.pack row)) :
    discarded_global c obj f i (.Section d) =
      ok (row.val[(index s).val]?.any fun p => decide (p.out_sec = 0#u32)) := by
  simp [index] at file table
  simp [discarded_global,FileId.impl.index,SymbolId.impl.index,Slice.index_usize,
    file,sect,alloc.vec.Vec.index_usize,table,SectionId.impl.index]
  cases row.val[s.val]? <;> simp [PlacementTarget.Insts.CoreCmpPartialEqPlacementTarget.eq,
    DROPPED,PlacementTarget.impl.DROPPED]

end LinkReference.Slots
