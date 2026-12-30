import GcExpand
import DenseRank
import SymbolEdge
import ArmedRecords

/-! The section that a symbol in an unwind record leads to. -/
open Aeneas Aeneas.Std Result bald_gc_mark bald_gc_mark.bald_gc_closure
open bald_input_types (InputSectionId FileId SymbolId)
open DenseRank GcExpand
namespace RecordTarget
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ]

/-- A local symbol leads to the section that defines it, and a global one to what its slot in the table of targets holds. -/
def leadsTo (obj : bald_input_types.ObjectFile) (file : FileId) (words : List Std.U64) (table : List GcTarget) (i : Nat) : Option InputSectionId :=
  if obj.symbols.val.length ≤ i then none
  else if i < obj.first_global.val then (SymbolEdge.homeOf obj i).map fun n => ⟨file,⟨BitVec.ofNat 32 n⟩⟩
  else table[before words i]?.bind sectionOf

theorem leads_exact (obj : bald_input_types.ObjectFile) (file : FileId) (words : Slice Std.U64) (rank : Slice Std.U32)
    (ranked : Ranked words.val rank.val) (table : Slice GcTarget) (symbol : SymbolId)
    (room : obj.symbols.val.length ≤ 64 * words.val.length)
    (row : ∀ i s, obj.symbols.val[i]? = some s → s.st_shndx.val = 0xffff → i < obj.shndx_ext.val.length) :
    targets.record_target obj file (words,rank) table symbol =
      ok (leadsTo obj file words.val table.val (UScalar.val (ty := .U32) symbol)) := by
  change Std.U32 at symbol
  have wide (n : Std.U32) : (UScalar.cast .Usize n : Std.Usize).val = n.val := by simp
  have size : (Slice.len obj.symbols).val = obj.symbols.val.length := by simp
  unfold targets.record_target leadsTo
  simp only [uncurry,bald_input_types.SymbolId.index,bind_ok,ge_iff_le,UScalar.le_equiv,UScalar.lt_equiv,wide,size]
  by_cases out : obj.symbols.val.length ≤ symbol.val
  · simp only [out,ite_true]
  simp only [out,ite_false]
  have inside : symbol.val < obj.symbols.val.length := by omega
  by_cases localSym : symbol.val < obj.first_global.val
  · simp only [localSym,ite_true]
    obtain ⟨s,found,is⟩ := SymbolEdge.home_exact obj (UScalar.cast .Usize symbol) (by rw [wide]; exact inside)
      (by simp only [wide]; exact row _ _ (List.getElem?_eq_getElem inside))
    rw [wide] at is
    rw [found,bind_ok,← is]
    cases s with
    | none => rfl
    | some n =>
      have back : (⟨BitVec.ofNat 32 n.val⟩ : Std.U32) = n := UScalar.eq_of_val_eq (Nat.mod_eq_of_lt n.hBounds)
      simp only [core.option.Option.map,targets.record_target.closure.Insts.CoreOpsFunctionFnOnceTupleSectionIdInputSectionId.call_once,
        targets.record_target.closure.Insts.CoreOpsFunctionFnOnceTupleSectionIdInputSectionId,bald_input_types.InputSectionId.new,bind_ok,Option.map_some,back]
      exact Straight.pass rfl _
  · simp only [localSym,ite_false]
    obtain ⟨i,run,-,is⟩ := index_exact words rank ranked (UScalar.cast .Usize symbol) (by rw [wide]; omega) (by rw [wide]; exact symbol.hBounds)
    rw [wide] at is
    rw [run]
    simp only [bind_ok,lift,core.slice.Slice.get,wide,is]
    cases found : table.val[before words.val symbol.val]? with
    | none => simp [core.option.Option.and_then,found,wide,is]
    | some w =>
      simp [core.option.Option.and_then,found,wide,is,targets.record_target.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared5GcTargetOptionInputSectionId,
        targets.record_target.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared5GcTargetOptionInputSectionId.call_once,section_exact]

/-- The group of one file's records: the section of a function keeps the sections that its record names. `call` stands for the closure
that `arm` makes, which calls `record_target`. -/
theorem arm_exact [Calls σ] (casts : ArmedRecords.Casts (σ := σ)) {F : Type} (call : core.ops.function.Fn F SymbolId (Option InputSectionId))
    (section_of : F) (obj : bald_input_types.ObjectFile) (file : FileId) (words : Slice Std.U64) (rank : Slice Std.U32)
    (ranked : Ranked words.val rank.val) (table : Slice GcTarget) (room : obj.symbols.val.length ≤ 64 * words.val.length)
    (row : ∀ i s, obj.symbols.val[i]? = some s → s.st_shndx.val = 0xffff → i < obj.shndx_ext.val.length)
    (calls : ∀ s, call.call section_of s = targets.record_target obj file (words,rank) table s)
    (ws : Slice Std.U32) (few : ws.val.length < 2^32) {g : bald_gc_unwind.ArmedFdeGroup}
    (run : bald_gc_unwind.arm_records (σ := σ) call obj.symbols ⟨ws⟩ section_of = ok g) :
    UnwindPass.Fits g ∧ g.fdes.val.length < 2^32 ∧ ∀ a b, UnwindPass.Keeps g a b ↔
      ∃ r ∈ ArmedRecords.parse ws.val, leadsTo obj file words.val table.val r.1.val = some a ∧
        ∃ n ∈ r.2, leadsTo obj file words.val table.val n.val = some b := by
  obtain ⟨is,fits,count⟩ := ArmedRecords.records_armed casts call section_of (fun s => leadsTo obj file words.val table.val s.val)
    (fun s o found => by rw [calls,leads_exact obj file words rank ranked table s room row] at found; exact (ok_injective found).symm)
    obj.symbols ws few _ run
  exact ⟨fits,by omega,ArmedRecords.keeps_exact is⟩

#print axioms leads_exact
#print axioms arm_exact
end RecordTarget
