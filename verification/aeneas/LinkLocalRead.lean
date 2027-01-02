import LinkLocalAbsolute
import LinkTargetLocal
import LinkTargetExtended

/-! Bridge the object-file view used during layout to the ELF records
decoded by the reference and by the replacement linker. -/
open Aeneas Aeneas.Std Result
open Locals Locals.bald_input_types Locals.bald_layout_placement
open Relr.Extracted.Reader
open LinkPlan LinkLayout LinkObjects LinkResolve Relr.Elf
namespace LinkReference.LocalValue
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

def symbol (s : Binding.Sym) : bald_elf_abi.Sym :=
  ⟨s.name, s.info, s.other, UScalar.cast .U16 s.shndx, s.value, s.size⟩

/-- Only the section placement is shared with the reference layout.
Neither the address of the symbol nor a precomputed local value is given. -/
def Placed (ctx : LocalLayout) (file : Std.Usize) (sec base : Nat) : Prop :=
  ∃ r p out, ctx.placements.val[file.val]? = some (Locals.bald_layout_placement.Placements.pack r) ∧ r.val[sec]? = some p ∧
    2 < p.out_sec.val ∧ ctx.outsecs.val[(~~~ p.out_sec).val]? = some out ∧
    out.addr.val + p.offset.val = base

variable {s : Binding.Sym} {key : Binding.Bytes} {sym : Objects.Symbol}
  {ctx : LocalLayout} {obj : ObjectFile} {file index : Std.Usize}

/-- Read a real section with the translated planner. Its number can
equal a reserved 16-bit ELF tag when it came from the index table. -/
theorem sectionAt {sec : Nat} (row : obj.symbols.val[index.val]? = some (symbol s))
    (field : Binding.SectionField obj.shndx_ext index.val s.shndx.val sec)
    (nonzero : 0 < sec) (lim : sec < 2^32) :
    ObjectFile.impl.sym_real_section obj index = ok (some (scalar sec)) ∧
    (symbol s).st_shndx.val ≠ 0 ∧ (symbol s).st_shndx.val ≠ 65521 := by
  obtain ⟨nz,abs,how⟩ := field.cast.physical nonzero lim
  refine ⟨?_,nz,abs⟩
  rcases how with ⟨eq,short⟩ | ⟨escape,word⟩
  · have same : UScalar.cast .U32 (symbol s).st_shndx = scalar sec := by
      apply UScalar.eq_of_val_eq
      rw [U16.cast_U32_val_eq]; refine eq.trans ?_
      exact ((BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt lim)).symm
    rw [realSection row nz short,same]
  · have eq : (symbol s).st_shndx = 65535#u16 := UScalar.eq_of_val_eq escape
    simp [ObjectFile.impl.sym_real_section,Slice.index_usize,row,eq,word,bald_elf_types.SHN_UNDEF,
      bald_elf_types.SHN_LORESERVE,bald_elf_types.SHN_XINDEX,SectionId.impl.from_u32]

/-- The two wrapping additions do not overflow in the reference's address range. -/
theorem ordinary (same : Binding.SameSymbol s key sym)
    (row : obj.symbols.val[index.val]? = some (symbol s)) (wide : obj.elf32 = false)
    (field : Binding.SectionField obj.shndx_ext index.val s.shndx.val sym.sect)
    (nonzero : 0 < sym.sect) (lim : sym.sect < 2^32) {base : Nat}
    (addr : Placed ctx file sym.sect base) (small : base + sym.value < 2^47) :
    ∃ v, value ctx file obj index = ok v ∧ v.val = base + sym.value := by
  obtain ⟨r,p,out,table,cell,live,placed,total⟩ := addr
  obtain ⟨sec,nz,notAbs⟩ := sectionAt row field nonzero lim
  have eq : (scalar sym.sect : Std.U32).val = sym.sect :=
    (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt lim)
  rw [← eq] at cell
  refine ⟨_,assignedAt row nz notAbs sec wide table cell live placed,?_⟩
  simp [symbol,same.value,Std.U64.size,Std.U64.numBits]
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
