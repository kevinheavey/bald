import LinkArchiveReads
import SystemImportOpened
import DriverLldProfile

/-! A link that only LLD's rules allow: `bald -static -o out lib.a c.o`, where `c.o` calls `f` from the archive in front of it.
GNU ld searches the archive before anything asks for `f`. The files are those of [LinkArchiveFiles](LinkArchiveFiles.lean). -/
namespace SystemLazy
open LinkReference LinkObjects LinkPlan Relr.Elf CoreLink LinkEvaluate LinkArchive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000

abbrev inv : Invocation := .driver "bald"
def args : List String := ["-static","-o","out","lib.a","c.o"]
computed parsed : ResultOf Command.State := (inv.interpret args : Snapshot _).run files
computed j1 : Command.Job := LinkArchive.jobOf parsed
computed src : ScriptSource.State := LinkArchive.st ((j1.read : Snapshot _).run files)
theorem sources : go j1.read files = .ok (src,none) := by rw [go_is]; kernel_rfl
noncomputable def flag (i : Nat) : ScriptSource.Flags := (((ScriptSource.filesOf src.files)[i]?).map Prod.snd).getD {}
theorem named : src.files = [.file "lib.a" (flag 0),.file "c.o" (flag 1)] := by kernel_rfl
theorem paths : ScriptSource.filesOf src.files = [("lib.a",flag 0),("c.o",flag 1)] := by kernel_rfl
theorem machine_ : SystemLink.Machine.ofFile member = some .x86 := by rw [← memb_is]; cbv
theorem target : go (System.target src) files = .ok .x86 := by
  unfold System.target
  have none_ : src.machine = none := by kernel_rfl
  simp only [none_,paths,List.forIn_cons,go_bind,objects_second,ok_bind,List.head?_cons,machine_,go_pure]
def opt (r : ResultOf SystemLink.Options) : SystemLink.Options := match r with | .ok s => s | .error _ => {output := ""}
computed o1 : SystemLink.Options := opt ((System.settings (System.yielding j1) .x86 none : Snapshot _).run files)
theorem setting : go (System.settings (System.yielding j1) .x86 none) files = .ok o1 := by rw [go_is]; kernel_rfl
/-- LLD's order of search. -/
theorem lazy_ : o1.lazy = true := by kernel_rfl

attribute [local cbv_opaque] SystemLink.relocTables
attribute [local cbv_eval] tables_plain Std.HashSet.contains_ofList Std.HashSet.isEmpty_emptyWithCapacity Std.HashSet.isEmpty_insert
  Std.HashMap.isEmpty_emptyWithCapacity Std.HashMap.isEmpty_insert Std.HashSet.contains_emptyWithCapacity Std.HashMap.getElem?_emptyWithCapacity Std.HashMap.toList_emptyWithCapacity
evaluated readCaller : ResultOf SystemLink.ObjectFile := SystemLink.ObjectFile.read "c.o" obj
evaluated readMember : ResultOf SystemLink.ObjectFile := SystemLink.ObjectFile.read "lib.a(f.o)" memb
evaluated object : SystemLink.ObjectFile := SystemImport.objectOf readCaller
evaluated part : SystemLink.ObjectFile := SystemImport.objectOf readMember
theorem reads_object : SystemLink.ObjectFile.read "c.o" caller = .ok object := by rw [← obj_is,readCaller_is,← object_is]; rfl
theorem reads_part : SystemLink.ObjectFile.read "lib.a(f.o)" member = .ok part := by rw [← memb_is,readMember_is,← part_is]; rfl
end SystemLazy
