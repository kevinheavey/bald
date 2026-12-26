import SystemExportCommand

/-! What the detailed linker reads in the object, and `System.opened` for the command. -/
namespace SystemExport
open LinkReference LinkObjects LinkPlan Relr.Elf CoreLink LinkEvaluate
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000
attribute [cbv_opaque] SystemLink.relocTables
attribute [cbv_eval] tables_plain Std.HashSet.contains_ofList Std.HashSet.isEmpty_emptyWithCapacity Std.HashSet.isEmpty_insert
  Std.HashMap.isEmpty_emptyWithCapacity Std.HashMap.isEmpty_insert Std.HashSet.contains_emptyWithCapacity Std.HashMap.getElem?_emptyWithCapacity Std.HashMap.toList_emptyWithCapacity
evaluated readObject : ResultOf SystemLink.ObjectFile := SystemLink.ObjectFile.read "e.o" eo
evaluated object : SystemLink.ObjectFile := SystemImport.objectOf readObject
theorem reads_object_ : SystemLink.ObjectFile.read "e.o" objectFile = .ok object := by rw [← eo_is,readObject_is,← object_is]; rfl
end SystemExport
