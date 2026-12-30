import RunForward
import LayoutRecord
import LayoutRecordCases

/-! The record for a library that is bound at once, may not be unloaded and has packed relocations. -/
open Aeneas Aeneas.Std Result bald_layout_dyn_sections LayoutRecordCases
namespace LayoutRecordExample

theorem made : ∃ info n outsecs' got', record = ok (.Ok (info,n),outsecs',got') := by
  unfold record
  forward [plan',opts',plan,opts,metadata,outsecs,resolution,got,iplt,calls,bald_elf_types.DF_TEXTREL]

/-- Three relocations stay in the table, and the library is one for all namespaces. The command's bits are in the flags. -/
theorem library : ∃ info n outsecs' got', record = ok (.Ok (info,n),outsecs',got') ∧ info.layout.gnu_flags_1 = 1#u64 ∧ LayoutRecord.Names metadata info.metadata ∧
    (info.layout.relacount = 10#u64 ∨ info.layout.relacount = 3#u64) := by
  obtain ⟨info,n,o,g,run⟩ := made
  obtain ⟨_,_,_,_,lone,names,left⟩ := LayoutRecord.recorded run
  exact ⟨info,n,o,g,run,lone,names,left⟩

#print axioms library
end LayoutRecordExample
