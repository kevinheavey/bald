import DriverHeaderShapeCalls
import DriverMapSettledResult

/-! Supply write_inner's block 62 from the PC directory of the same
measured request. The budget is on operands, before calling file_size.
The section_file_bytes result can be any u64 on the small path. -/
open Aeneas Aeneas.Std Result
namespace DriverMappedBytes
open DriverProductionExtent DriverHeaderShape
open DriverMapSettled (Source Fits fileSize)
open bald_output_section_headers

def source (r : Request) (z : Sized) (names : bald_output_section_headers.SectionNames)
    (sections : Std.U64) : Source :=
  ⟨names,Slice.len r.tail.order,r.dataEnd.val,z.tables.symtab_size.val,
    z.tables.strtab_size.val,sections.val⟩

def budget (r : Request) : Prop :=
  r.last + 4 * r.symbols + nameLength r + 12 + 64 * (r.tail.order.val.length + 5) ≤ 65536

variable {r : Request} {a : BaldStage.Addresses} {z : Sized}

/-- Reuse the producer's translated section_names, headers and file_size.
In particular a coincident final length cannot substitute for the same
symbol offset, symbol count, table end and output count. -/
theorem sameSize (arch : r.tail.arch = .X86_64) (exactSize : Exact r z)
    (dir : Directory r z) (small : budget r) (sections : Std.U64) :
    ∃ names, section_names r.tail.outsecs r.tail.order (!r.strip) = ok names ∧
      ∃ fit : Fits (source r z names sections),
        fileSize (DriverMapSettled.tables _ fit) = ok z.size ∧
        (source r z names sections).sym = z.tables.symtab_off.val := by
  obtain ⟨names,last,rn,nlen,_,end_,built,_,size⟩ := dir.calls
  let s := source r z names sections
  have sym : s.sym = z.tables.symtab_off.val := exactSize.base.symm
  have endTable : s.last = r.last := by
    change r.start + z.tables.symtab_size.val + z.tables.strtab_size.val = _
    rw [exactSize.symbols,exactSize.names]
    rfl
  have count : s.symBytes / 24 = r.symbols := by
    change z.tables.symtab_size.val / 24 = _
    rw [exactSize.symbols,Nat.mul_div_cancel _ (by decide)]
  have fit : Fits s := by
    constructor
    · change sections.val < 2^64
      scalar_tac
    · rw [endTable,count]
      change r.last + 4 * r.symbols + names.bytes.val.length + 12 +
        64 * ((Slice.len r.tail.order).val + 5) ≤ _
      simpa [nlen,budget] using small
  let t := DriverMapSettled.tables s fit
  have start : t.sym = z.tables.symtab_off := UScalar.eq_of_val_eq sym
  have finish : t.last = last := UScalar.eq_of_val_eq (endTable.trans end_.symm)
  have number : t.symbols = word (z.tables.symtab_size.val / 24) := by
    apply UScalar.eq_of_val_eq
    rw [val_word (by have := z.tables.symtab_size.hBounds; scalar_tac)]
    rfl
  refine ⟨names,rn,fit,?_,sym⟩
  rw [arch] at size
  change fileSize t = _
  unfold fileSize
  rw [start,finish,number]
  change (do
    let p ← SectionNames.headers names last (word (z.tables.symtab_size.val / 24)) false
    SectionHeaderPlan.file_size p .X86_64 z.tables.symtab_off (Slice.len r.tail.order)) = _
  simp only [built,bind_tc_ok]
  exact size

theorem measured (ready : r.Ready a) (plain : r.tail.emit_relocs.val = [])
    (order : r.tail.order.val.length = 3 ∨ r.tail.order.val.length = 2)
    (bytes : SectionNames.room r.tail.outsecs.val r.tail.order.val =
      if r.tail.order.val.length = 3 then 17 else 12)
    (small : budget r) (sections : Std.U64) :
    ∃ z names, run r = ok z ∧ Exact r z ∧ extent r = some z.size.val ∧
      a.finish ≤ z.size.val ∧ section_names r.tail.outsecs r.tail.order (!r.strip) = ok names ∧
      ∃ fit : Fits (source r z names sections),
        fileSize (DriverMapSettled.tables _ fit) = ok z.size ∧
        (source r z names sections).sym = z.tables.symtab_off.val := by
  obtain ⟨z,call,ex,len,lo,_⟩ := DriverProductionExtent.measured ready
  have dir := directory ready plain order bytes call ex.symbols ex.strings ex.names ex.rows
  obtain ⟨names,rn,h⟩ := sameSize ready.arch ex dir small sections
  exact ⟨z,names,call,ex,len,lo,rn,h⟩

#print axioms sameSize
#print axioms measured
end DriverMappedBytes
