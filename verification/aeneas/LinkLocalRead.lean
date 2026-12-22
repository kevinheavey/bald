import LinkLocalAbsolute
import LinkTargetLocal

/-! Bridge the object-file view used during layout to the ELF records
decoded by the reference and by the replacement linker. -/
open Aeneas Aeneas.Std Result
open Locals Locals.bald_input_types Locals.bald_layout_placement
open LinkPlan LinkLayout LinkObjects LinkResolve Relr.Elf
namespace LinkReference.LocalValue
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

def symbol (s : Binding.Sym) : bald_elf_abi.Sym :=
  ⟨s.name, s.info, s.other, UScalar.cast .U16 s.shndx, s.value, s.size⟩

/-- Only the section placement is shared with the reference layout.
Neither the address of the symbol nor a precomputed local value is given. -/
def Placed (ctx : LocalLayout) (file : Std.Usize) (sec base : Nat) : Prop :=
  ∃ r p out, ctx.placements.val[file.val]? = some r ∧ r.val[sec]? = some p ∧
    2 < p.out_sec.val ∧ ctx.outsecs.val[(~~~ p.out_sec).val]? = some out ∧
    out.addr.val + p.offset.val = base

variable {s : Binding.Sym} {key : Binding.Bytes} {sym : Objects.Symbol}
  {ctx : LocalLayout} {obj : ObjectFile} {file index : Std.Usize}

private theorem sectionEq (same : Binding.SameSymbol s key sym) (fit : sym.sect < 0xff00) :
    (symbol s).st_shndx.val = sym.sect := by
  simp [symbol, same.sect.direct fit]
  omega

/-- The two wrapping additions do not overflow in the reference's address range. -/
theorem ordinary (same : Binding.SameSymbol s key sym)
    (row : obj.symbols.val[index.val]? = some (symbol s)) (wide : obj.elf32 = false)
    (nonzero : 0 < sym.sect) (lim : sym.sect < 0xff00) {base : Nat}
    (addr : Placed ctx file sym.sect base) (small : base + sym.value < 2^47) :
    ∃ v, value ctx file obj index = ok v ∧ v.val = base + sym.value := by
  obtain ⟨r,p,out,table,cell,live,placed,total⟩ := addr
  have eq := sectionEq same (by omega)
  rw [← eq] at cell
  refine ⟨_,assigned row (by omega) (by omega) wide table cell live placed,?_⟩
  simp [symbol, same.value, Std.U64.size, Std.U64.numBits]
  omega

theorem absoluteRead (same : Binding.SameSymbol s key sym)
    (row : obj.symbols.val[index.val]? = some (symbol s)) (wide : obj.elf32 = false)
    (abs : sym.sect = inputAbs) (fits : file.val ≤ Std.U32.rMax)
    (small : index.val ≤ Std.U32.rMax) :
    ∃ v, value ctx file obj index = ok v ∧ v.val = sym.value := by
  have eq : (symbol s).st_shndx = 65521#u16 := by
    apply UScalar.eq_of_val_eq
    simp [symbol,same.sect.absolute abs,shnAbs]
  exact ⟨_,absolute row eq wide fits small,same.value⟩

end LinkReference.LocalValue
