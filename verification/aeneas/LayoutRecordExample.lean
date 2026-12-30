import RunForward
import LayoutRecord
import LayoutRecordCases
import RecordFlags
import DynamicTagsExample

/-! The record for a library that is bound at once, may not be unloaded and has packed relocations. -/
open Aeneas Aeneas.Std Result bald_layout_dyn_sections LayoutRecordCases
namespace LayoutRecordExample

theorem made : ∃ info n outsecs' got', record = ok (.Ok (info,n),outsecs',got') := by
  unfold record
  forward [plan',opts',plan,opts,metadata,outsecs,resolution,got,iplt,calls,bald_elf_types.DF_TEXTREL,bald_elf_types.DF_BIND_NOW,bald_elf_types.DF_1_PIE,bald_elf_types.DF_1_NOW]

/-- Three relocations stay in the table, and the library is one for all namespaces. The command's bits are in the flags. -/
theorem library : ∃ info n outsecs' got', record = ok (.Ok (info,n),outsecs',got') ∧ info.layout.gnu_flags_1 = 1#u64 ∧ LayoutRecord.Names metadata info.metadata ∧
    (info.layout.relacount = 10#u64 ∨ info.layout.relacount = 3#u64) := by
  obtain ⟨info,n,o,g,run⟩ := made
  obtain ⟨_,_,_,_,_,lone,names,left⟩ := LayoutRecord.recorded run
  exact ⟨info,n,o,g,run,lone,names,left⟩

/-- What this command asks for: `ld.bfd -shared -z now -z origin -z nodelete -z unique`. -/
def asked : SystemLink.Stages.Wanted := { (default : SystemLink.Stages.Wanted) with shared := true, now := true, origin := true, flags1 := 136, lone := true }

/-- **The flags in the record are those that the claim asks for.** The writer gets them with the names and the places of another library. -/
theorem flags : ∃ info n outsecs' got', record = ok (.Ok (info,n),outsecs',got') ∧
    RecordFlags.Flags { DynamicTagsExample.library.dynamic with layout := { DynamicTagsExample.library.dynamic.layout with
      dt_flags := info.layout.dt_flags, dt_flags_1 := info.layout.dt_flags_1, gnu_flags_1 := info.layout.gnu_flags_1 } } asked := by
  obtain ⟨info,n,o,g,run⟩ := made
  refine ⟨info,n,o,g,run,RecordFlags.told run ⟨rfl,rfl,rfl,fun _ => rfl,rfl,by decide,rfl,rfl⟩ ⟨rfl,rfl,rfl⟩ nofun⟩

#print axioms library
#print axioms flags
end LayoutRecordExample
