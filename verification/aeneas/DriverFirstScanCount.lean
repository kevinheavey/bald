import DriverScanJoin

/-! Bound the actual parser side tables, including unallocated sections.
A slot with a table must name a loaded reference target in this subset.
A slot without one is the translated empty array. -/
open Aeneas Aeneas.Std Result LinkBytes ParseReturns
namespace LinkReference.Equivalence.DriverFirstScanCount
open DriverReadJoin (Reader Eligible Delivered Contracts)
open Relr.Elf.Objects (FileInfo)
open bald_input_parse bald_input_parse.DriverProductionCarry
set_option maxHeartbeats 1600000

def targets (b : ByteArray) (f : FileInfo) : Bool :=
  f.sections.toList.all fun w =>
    if w.kind == 4 || w.kind == 1073741844 || w.kind == 9 then
      (f.sections[w.info]?).any fun s =>
        s.flags &&& 2 != 0 && (Edited.rowsFor b f s).any fun rs => decide (rs.length < 2^32)
    else true

theorem bound {σ τ : Type} [Foreign σ] [Calls σ] [bald_output_apply_types.Foreign τ]
    (reader : Reader σ τ) (laws : Contracts reader)
    {n path b f u} (good : Eligible path b f) (got : Delivered reader n path b f u)
    (test : targets b f = true) :
    ∀ k < f.sections.size, (u.rows k).length < 2^32 := by
  obtain ⟨read,_,d,a,eq,_,call,_,_,rfl,_⟩ := got
  subst b
  have validation : reader.storage.lld_input_validation = ok false := by
    rw [DriverProductionParse.validation,laws.gnu]
  obtain ⟨_,_,_,o,⟨p,relocs,isRelas,_⟩,_⟩ := object_run laws.layouts rfl call good.2.1
  have tables := LinkObjects.tables good.2.1
  have len : a.sections.val.length = f.sections.size := by
    rw [← o.repaired.length_eq]; exact (rows_agree o.headers tables).1
  have few : a.sections.val.length < 2^32 := by rw [len]; exact tables.2.1
  obtain ⟨q,_,sections,_,all,_,slots⟩ := reader_ok validation few (fun none_ j x here is => by
    have := o.seen.rows none_ j x (List.getElem?_eq_some_iff.mp here).1 here
    unfold IsTable at is
    omega) relocs
  intro k lt
  have small : k < a.sections.val.length := by rw [len]; exact lt
  let i := Std.Usize.ofNatCore k (by have := a.sections.property; scalar_tac)
  have value : i.val = k := by simp [i]
  have inside : i.val < a.sections.val.length := by rw [value]; exact small
  obtain ⟨r,slot⟩ := slots i inside
  rcases all i (by rw [sections]; exact inside) r slot with ⟨rfl,_⟩ | ⟨j,x,here,table,info,_⟩
  · rw [← isRelas] at slot
    change (rows a.relas k).length < _
    rw [← value,rows_of slot,List.length_map]
    exact Nat.zero_lt_succ _
  rw [sections] at here
  obtain ⟨_,w,repaired,atW,_,row⟩ := section_read o tables here
  obtain ⟨_,kind,_,_,_,_,arg,_⟩ := same_kind repaired
  have atTable := List.all_eq_true.mp test w
    (List.mem_of_getElem? (by rw [Array.getElem?_toList]; exact atW))
  have tag : w.kind = 4 ∨ w.kind = 1073741844 ∨ w.kind = 9 := by
    unfold IsTable at table
    have is : x.sh_type.val = w.kind := kind ▸ row.kind
    rwa [← is]
  have which : w.info = k := by
    have is : x.sh_info.val = w.info := arg ▸ row.info
    exact is.symm.trans (info.trans value)
  simp only [Bool.or_eq_true,beq_iff_eq,or_assoc,tag,ite_true,which] at atTable
  obtain ⟨s,atS,loaded,rs,found,size⟩ : ∃ s, f.sections[k]? = some s ∧ s.flags &&& 2 ≠ 0 ∧
      ∃ rs, Edited.rowsFor (bytes d.val) f s = some rs ∧ rs.length < 2^32 := by
    simpa [Option.any_eq_true, and_assoc] using atTable
  have mem : s ∈ f.sections.toList := List.mem_of_getElem? (by rw [Array.getElem?_toList]; exact atS)
  have bits := List.all_eq_true.mp (DriverScanText.plain good) s mem
  simp only [Bool.and_eq_true,beq_iff_eq] at bits
  have exact_ := read.relocations s mem loaded bits.1.1 rs found
  rw [(tables.2.2.1 _ _ atS).2.1] at exact_
  rw [← exact_,List.length_map] at size
  exact size

#print axioms bound
end LinkReference.Equivalence.DriverFirstScanCount
