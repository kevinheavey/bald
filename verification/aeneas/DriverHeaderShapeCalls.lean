import DriverHeaderShapeNames
import DriverProductionExtent

/-! Observe the actual operands of DriverProductionExtent.run. In particular
the file_size base is the start of .symtab, while headers takes the end of
.strtab. A short order excludes .symtab_shndx even with symbols present. -/
open Aeneas Aeneas.Std Result
namespace DriverHeaderShape
open DriverProductionExtent bald_output_section_headers

private theorem unbind {α β : Type} {x : Result α} {f : α → Result β} {b : β}
    (h : (x >>= f) = ok b) : ∃ a, x = ok a ∧ f a = ok b := by
  cases x <;> simp_all

/-- The optional last host contributes ".bss" plus its terminator. -/
def nameLength (r : Request) :=
  (if r.tail.order.val.length = 3 then 17 else 12) + (if r.strip then 11 else 27)

def rowCount (r : Request) := r.tail.order.val.length + (if r.strip then 2 else 4)

/-- Outputs, including the intermediate calls whose names and offsets
the existential in HeaderPlan.Shaped alone does not identify. -/
structure Directory (r : Request) (z : Sized) : Prop where
  calls : ∃ names last,
    section_names r.tail.outsecs r.tail.order (!r.strip) = ok names ∧
    names.bytes.val.length = nameLength r ∧
    z.tables.strtab_off + z.tables.strtab_size = ok last ∧ last.val = r.last ∧
    SectionNames.headers names last (word (z.tables.symtab_size.val / 24)) false = ok z.plan ∧
    SectionHeaderPlan.count z.plan (Slice.len r.tail.order) = ok z.count ∧
    SectionHeaderPlan.file_size z.plan r.tail.arch z.tables.symtab_off
      (Slice.len r.tail.order) = ok z.size
  order : r.tail.order.val.length = 3 ∨ r.tail.order.val.length = 2
  omitted : z.plan.symtab_shndx = none
  adjacent : z.plan.shstrtab_off.val = r.last
  offset : z.plan.shoff.val = RunPacking.up 8 (r.last + nameLength r)
  rows : z.count.val = rowCount r
  endFile : z.size.val = z.plan.shoff.val + 64 * rowCount r

variable {r : Request} {a : BaldStage.Addresses} {z : Sized}

theorem directory (h : r.Ready a) (plain : r.tail.emit_relocs.val = [])
    (order : r.tail.order.val.length = 3 ∨ r.tail.order.val.length = 2)
    (bytes : SectionNames.room r.tail.outsecs.val r.tail.order.val =
      if r.tail.order.val.length = 3 then 17 else 12)
    (call : run r = ok z) (symbols : z.tables.symtab_size.val = r.symbols * 24)
    (strtab : z.tables.strtab_off.val = r.start + r.symbols * 24)
    (length : z.tables.strtab_size.val = r.strings)
    (total : z.size.val = z.plan.shoff.val + 64 * z.count.val) : Directory r z := by
  have tablesOn : r.headers = !r.strip := by simp [Request.headers,plain]
  obtain ⟨n,names,nlen,indices⟩ := nameBytes r.tail.outsecs r.tail.order (!r.strip)
    h.valid h.short (by omega)
  obtain ⟨n',names',named⟩ := SectionNames.names r.tail.outsecs r.tail.order (!r.strip) h.valid h.short
  obtain rfl := Result.ok_injective (names.symm.trans names')
  have len : n.bytes.val.length = nameLength r := by
    rw [nlen,bytes,nameLength]; cases r.strip <;> rfl
  have width : bald_layout_placement.sym_size r.tail.arch = ok 24#u64 := by
    simp [h.arch,bald_layout_placement.sym_size,bald_elf_types.Arch.is_32bit]
  unfold run at call
  rw [tablesOn,names,bind_ok,width,bind_ok] at call
  obtain ⟨base,_,rest⟩ := unbind call
  obtain ⟨last,add,rest⟩ := unbind rest
  obtain ⟨p,headers,rest⟩ := unbind rest
  obtain ⟨c,count,rest⟩ := unbind rest
  obtain ⟨size,file,eq⟩ := unbind rest
  obtain rfl := Result.ok_injective eq
  let t := tables r base 24#u64
  change t.strtab_off + t.strtab_size = ok last at add
  change SectionNames.headers n last (word (t.symtab_size.val / 24)) false = ok p at headers
  have sym : t.symtab_size.val = r.symbols * 24 := symbols
  have off : t.strtab_off.val = r.start + r.symbols * 24 := strtab
  have strings : t.strtab_size.val = r.strings := length
  have small := h.small
  unfold Request.last at small
  obtain ⟨v,added,_,val⟩ := Straight.plus64 t.strtab_off t.strtab_size
    (by rw [off,strings,Std.U64.max_eq]; omega)
  obtain rfl := Result.ok_injective (add.symm.trans added)
  have finish : last.val = r.last := by rw [val,off,strings]; rfl
  have num : (word (t.symtab_size.val / 24)).val = r.symbols := by
    rw [sym,Nat.mul_div_cancel _ (by decide),val_word (by omega)]
  have low := h.small
  obtain ⟨p',made,bare,placed⟩ := SectionPlan.planned n last (word (t.symtab_size.val / 24))
    false (by rw [num,finish,len]; unfold nameLength; split_ifs <;> omega)
  obtain rfl := Result.ok_injective (headers.symm.trans made)
  have no : p.symtab_shndx = none := by
    have e := placed.names.2.2.1.trans indices
    simpa using e
  have adjacent := (placed.adjacent no).trans finish
  have gap := placed.rows bare
  rw [placed.bytes,len,adjacent] at gap
  have offset : p.shoff.val = RunPacking.up 8 (r.last + nameLength r) := by
    unfold RunPacking.up; omega
  have number : (Slice.len r.tail.order).val = r.tail.order.val.length := by simp
  obtain ⟨_,_,_,rows⟩ := SectionPlan.sized p base (Slice.len r.tail.order)
    (by rw [number]; unfold nameLength at gap; split_ifs at gap <;> omega)
  obtain ⟨c',count',vc⟩ := rows bare
  obtain rfl := Result.ok_injective (count.symm.trans count')
  have rows : c.val = rowCount r := by
    rw [vc,number,SectionPlan.extra,placed.names.1,named.symtab.1,no]
    unfold rowCount
    cases r.strip <;> rfl
  refine ⟨⟨n,last,names,len,add,finish,headers,count,file⟩,order,no,adjacent,offset,rows,?_⟩
  have end_ : size.val = p.shoff.val + 64 * c.val := total
  change size.val = p.shoff.val + _
  rw [end_,rows]

#print axioms directory
end DriverHeaderShape
