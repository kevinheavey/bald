import BaldStage
import DriverMissingPair

/-! The caller in the GNU missing pair. Decode its actual section and
symbol tables and compare the RELA entry with the reference use. -/
namespace LinkReference.Equivalence.DriverRefusalRows
open Aeneas Aeneas.Std Result
open DriverGnuDomain.MissingPair LinkEvaluate
open Relr.Elf.Objects (FileInfo Section readInfoAs)
open bald_output_apply_types
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def text : Relr.Elf.Objects.Section := ⟨1,1,6,64,8,0,0,0⟩

def caller : FileInfo :=
  ⟨#[⟨0,0,0,0,0,0,0,0⟩,text,⟨2,4,64,168,24,5,1,24⟩,⟨3,1,3,72,1,0,0,0⟩,
      ⟨4,8,3,73,0,0,0,0⟩,⟨5,2,0,80,72,6,1,24⟩,⟨6,3,0,152,10,0,0,0⟩,⟨7,3,0,192,49,0,0,0⟩],5,
    #[⟨[],0,0,0,0,0⟩,⟨[95,115,116,97,114,116],1,16,0,0,0⟩,⟨[103],0,16,0,0,0⟩]⟩

theorem caller_read : readInfoAs 8 1 first = .ok caller := by kernel_rfl

def referenceRow (r : SystemLink.Reloc) : LinkCrel.Record :=
  ⟨r.offset,r.symbol,r.code,(BitVec.ofInt 64 r.addend).toNat⟩

def pc : bald_elf_abi.Rela := ⟨3#u64,0x200000002#u64,(-4)#i64⟩

theorem caller_row : Edited.rowsFor first caller text = some [referenceRow use] := by kernel_rfl

theorem changed : Edited.rowsFor ⟨first.data.set! 176 1⟩ caller text ≠ some [referenceRow use] ∧
    Edited.rowsFor ⟨first.data.set! 184 253⟩ caller text ≠ some [referenceRow use] := by
  decide +kernel

private theorem unique (r : bald_elf_abi.Rela) (h : BaldStage.record r = referenceRow use) :
    r = pc := by
  have equal : BaldStage.record r = BaldStage.record pc := h.trans (by kernel_rfl)
  simp only [BaldStage.record,LinkCrel.Record.mk.injEq] at equal
  obtain ⟨off,sym,ty,add⟩ := equal
  have info : r.r_info.val = pc.r_info.val := by omega
  have a : r.r_addend = pc.r_addend := (IScalar.eq_equiv_bv_eq _ _).mpr (BitVec.eq_of_toNat_eq add)
  obtain ⟨r,i,z⟩ := r
  exact congrArg₂ (fun o n => bald_elf_abi.Rela.mk o n z) (UScalar.eq_of_val_eq off)
    (UScalar.eq_of_val_eq info) |>.trans
      (congrArg (bald_elf_abi.Rela.mk pc.r_offset pc.r_info) a)

variable {τ : Type} [Foreign τ] {u : BaldStage.Parsed τ}

/-- The original order and multiplicity of the loaded relocation table. -/
theorem exactRows (h : BaldStage.Reads u first caller) : u.rows 1 = [pc] := by
  have e := h.relocations text (by simp [caller]) (by decide) (by decide) _ caller_row
  change (u.rows 1).map BaldStage.record = [referenceRow use] at e
  cases l : u.rows 1 with
  | nil => simp [l] at e
  | cons x xs =>
    simp [l] at e
    rw [unique x e.1,e.2]

theorem textAt (h : BaldStage.Reads u first caller) :
    ∃ sh, u.file.sections.val[1]? = some sh ∧ BaldStage.SameSection sh text := by
  obtain ⟨len,get⟩ := List.forall₂_iff_get.mp h.sections
  have lt : 1 < u.file.sections.val.length := by rw [len]; decide
  exact ⟨_,List.getElem?_eq_getElem lt,get 1 lt (by decide)⟩

theorem nameAt (h : BaldStage.Reads u first caller) {sh}
    (at_ : u.file.sections.val[1]? = some sh) :
    BaldStage.text u.file.shstrtab sh.sh_name.val = [46,116,101,120,116] := by
  exact (h.headers 1 sh at_).2 ⟨7,3,0,192,49,0,0,0⟩ (by kernel_rfl) rfl _ (by kernel_rfl)

theorem firstGlobal (h : BaldStage.Reads u first caller) : u.file.first_global.val = 1 := by
  have lo := h.globals (by decide) 0 ⟨[],0,0,0,0,0⟩ (by rfl)
  have hi := h.globals (by decide) 1 ⟨[95,115,116,97,114,116],1,16,0,0,0⟩ (by rfl)
  have a := lo.mp (by decide)
  have b := mt hi.mpr (by decide)
  omega

theorem symbolAt (h : BaldStage.Reads u first caller) :
    ∃ x, u.file.symbols.val[2]? = some x ∧ x.st_info = 16#u8 ∧
      BaldStage.text u.file.strtab x.st_name.val = [103] ∧
      ∃ k, u.file.sym_shndx 2#usize = ok k ∧ BaldStage.index x k.val = 0 := by
  have lt : 2 < u.file.symbols.val.length := by rw [h.symbols.1]; decide
  have at_ := List.getElem?_eq_getElem lt
  have same := h.symbols.2 2 _ ⟨[103],0,16,0,0,0⟩ at_ (by rfl)
  obtain ⟨n,k,eq,run,index⟩ := same.sect
  have num : n = 2#usize := UScalar.eq_of_val_eq eq
  subst n
  exact ⟨_,at_,UScalar.eq_of_val_eq same.info,same.spelling,k,run,index⟩

#print axioms caller_read
#print axioms caller_row
#print axioms changed
#print axioms exactRows
#print axioms textAt
#print axioms nameAt
#print axioms firstGlobal
#print axioms symbolAt
end LinkReference.Equivalence.DriverRefusalRows
