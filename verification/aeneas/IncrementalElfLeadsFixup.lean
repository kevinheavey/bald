import IncrementalElfLeadsBatch
import LinkRepairRefines

/-! The static executable PC32 path of the replacement writer. These
relocations are direct calls with the displacement relative to the end
of its four-byte field. Pointer loads require a different policy. -/
open Aeneas Aeneas.Std Result LinkRepair.Extracted bald_elf_replace_reloc
namespace IncrementalElfLeads

def target (body : Std.U64) : Target :=
  ⟨body,0#u64,false,none,none,none,false,true,false,false,false,none,none⟩

def context : Context := ⟨false,false,false,false,none⟩

def fixup (base : Std.U64) (rel : Rel) (body : Std.U64) (src : Data) :=
  bald_elf_replace_reloc.apply src base true (rel.kind,rel.offset,rel.addend) (target body) context

def OrdinaryCall (rel : Rel) : Prop :=
  rel.kind = 2#u32 ∧ rel.addend = (-4)#i64 ∧ rel.offset.val ≤ Std.Usize.max

def Applied : Step := fun base rel body src dst =>
  OrdinaryCall rel ∧ fixup base rel body src = ok (.Ok none,dst)

def Fits (base : Std.U64) (rel : Rel) (body : Std.U64) (src : Data) : Prop :=
  LinkRepair.Mir.fitsSigned (delta base.val rel.offset.val body.val) = true ∧
    rel.offset.val + 4 ≤ src.val.length

theorem decision (base : Std.U64) (rel : Rel) (body : Std.U64) (src : Data) (call : OrdinaryCall rel) :
    (Fits base rel body src ∧ ∃ dst, Applied base rel body src dst ∧ Effect base rel.offset.val body src dst) ∨
    (¬Fits base rel body src ∧ ∃ msg, fixup base rel body src = ok (.Err msg,src)) := by
  obtain ⟨kind,add,host⟩ := call
  obtain ⟨⟨result,dst⟩,run,e⟩ := returns (writer .pc32 ⟨by decide,by decide⟩ rfl
    0 src base rel.offset true (-4)#i64 (target body) context (by simp [target]) rfl rfl host)
  have raw : fixup base rel body src = ok (result,dst) := by
    rw [fixup,kind,add]
    exact run
  simp only [LinkRepair.Mir.run,show ((-4)#i64).val = -4 from rfl,show (target body).address = body from rfl,
    Bool.and_eq_true,decide_eq_true_eq] at e
  split at e
  · rename_i fit
    simp only [effect] at e
    obtain ⟨rfl,_,bytes⟩ := e
    refine .inl ⟨fit,dst,⟨⟨kind,add,host⟩,raw⟩,by simpa [octets] using fit.2,fit.1,?_⟩
    rw [List.map_take,List.map_drop] at bytes
    exact bytes
  · rename_i fit
    simp only [effect] at e
    obtain ⟨⟨msg,rfl⟩,rfl⟩ := e
    exact .inr ⟨fit,msg,raw⟩

theorem exact_fixup : Exact Applied := by
  rintro base rel body src dst ⟨call,run⟩
  obtain ⟨_,other,⟨_,done⟩,bytes⟩ | ⟨_,msg,err⟩ := decision base rel body src call
  · rw [run,ok.injEq] at done
    cases done
    exact bytes
  · simp [run] at err

#print axioms decision
#print axioms exact_fixup
end IncrementalElfLeads
