import DriverPlacedWordJoin
import DriverPositiveExampleInput

/-! The object reader and the actual file bytes. Project only the
fields used by the source copy, relocation and definition. -/
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section
open LinkReference.Equivalence.DriverPositiveExample
open DriverProductionApplyTables DriverProductionApplyValue
open Relr.Elf (number)
namespace DriverPlacedWord

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def rawBytes : List Std.U8 := PC.first.data.toList.map fun b => ⟨b.toBitVec⟩

def field (b : ByteArray) (idx off count : Nat) : Nat :=
  number b (number b 40 8 + number b 58 2 * idx + off) count

def record : SharedTypes.bald_elf_abi.Rela :=
  let p := field PC.first 2 24 8
  let get := fun i => (⟨BitVec.ofNat 64 (number PC.first (p+i) 8)⟩ : Std.U64)
  ⟨get 0,get 8,UScalar.hcast .I64 (get 16)⟩

def definition : SymbolValues.Sym :=
  let b := LinkShared.second
  let p := field b 4 24 8 + field b 4 56 8
  ⟨⟨BitVec.ofNat 32 (number b p 4)⟩,⟨BitVec.ofNat 8 (number b (p+4) 1)⟩,
   ⟨BitVec.ofNat 8 (number b (p+5) 1)⟩,⟨BitVec.ofNat 16 (number b (p+6) 2)⟩,
   ⟨BitVec.ofNat 64 (number b (p+8) 8)⟩,⟨BitVec.ofNat 64 (number b (p+16) 8)⟩⟩

theorem geometry :
    SystemLink.ObjectFile.read "a.o" PC.first = .ok PC.a ∧
    field PC.first 1 8 8 = 6 ∧ field PC.first 1 32 8 = 8 ∧
    bytes.val = (rawBytes.drop (field PC.first 1 24 8)).take 8 ∧
    field PC.first 1 24 8 + 8 ≤ rawBytes.length ∧
    field PC.first 2 4 4 = 4 ∧ field PC.first 2 44 4 = 1 ∧
    field PC.first 2 32 8 = 24 ∧ field PC.first 2 56 8 = 24 ∧
    record = ⟨3#u64,0x200000002#u64,(-4)#i64⟩ ∧
    field LinkShared.second 4 4 4 = 2 ∧ field LinkShared.second 4 56 8 = 24 ∧
    definition = ⟨1#u32,16#u8,0#u8,1#u16,0#u64,0#u64⟩ := by
  refine ⟨PC.read_a,?_,?_,?_,by decide +kernel,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> kernel_rfl

variable {σ α ρ : Type} [Foreign σ] [SharedTypes.Foreign α] [bald_layout_assign_symbols.Foreign ρ]

structure Projected (us : List (BaldStage.Parsed α)) (f : File σ) (x : Site ρ) : Prop where
  data : f.obj.data.val = rawBytes
  header : ∃ h, f.obj.sections.val[1]? = some h ∧ h.sh_flags.val = field PC.first 1 8 8 ∧
    h.sh_size.val = field PC.first 1 32 8 ∧ h.sh_offset.val = field PC.first 1 24 8
  parsed : ∃ u, us[0]? = some u ∧ u.file.first_global = f.obj.first_global ∧
    u.rows 1 = [record]
  provider : x.id.file.val = 1 ∧ x.id.sym.val = 1 ∧ x.sym = definition

theorem Projected.source {us : List (BaldStage.Parsed α)} {f : File σ} {x : Site ρ}
    (p : Projected us f x) :
    Input us f ∧ x.id.file.val = 1 ∧ x.sec.val = 1 ∧ x.sym.st_value.val = 0 := by
  obtain ⟨_,flags,size,src,len,_,_,_,_,raw,_,_,sym⟩ := geometry
  obtain ⟨h,here,fl,sz,off⟩ := p.header
  obtain ⟨u,first,fg,rows⟩ := p.parsed
  have defn := p.provider.2.2.trans sym
  refine ⟨⟨⟨h,here,UScalar.eq_of_val_eq (fl.trans flags),UScalar.eq_of_val_eq (sz.trans size),
    by rw [off,p.data]; exact src,by rw [off,p.data]; exact len⟩,u,first,fg,?_⟩,p.provider.1,?_,?_⟩
  · rw [rows,raw]; rfl
  · rw [Site.sec,defn]; rfl
  · rw [defn]; rfl

#print axioms geometry
#print axioms Projected.source
end DriverPlacedWord
