import SystemImportCommand
import EvaluateMatch

/-! What the detailed linker reads in the object and the library. -/
namespace SystemImport
open LinkReference LinkObjects LinkPlan Relr.Elf CoreLink LinkEvaluate
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000
attribute [cbv_opaque] SystemLink.relocTables
attribute [cbv_eval] tables_plain Std.HashSet.contains_ofList Std.HashSet.isEmpty_emptyWithCapacity Std.HashSet.isEmpty_insert
  Std.HashMap.isEmpty_emptyWithCapacity Std.HashMap.isEmpty_insert Std.HashSet.contains_emptyWithCapacity Std.HashMap.getElem?_emptyWithCapacity Std.HashMap.toList_emptyWithCapacity
evaluated readObject : ResultOf SystemLink.ObjectFile := SystemLink.ObjectFile.read "m.o" mo
evaluated readLibrary : ResultOf SystemLink.SharedFile := SystemLink.SharedFile.read "l.so" "l.so" so
def objectOf : ResultOf SystemLink.ObjectFile → SystemLink.ObjectFile | .ok s => s | .error _ => default
def libraryOf : ResultOf SystemLink.SharedFile → SystemLink.SharedFile | .ok s => s | .error _ => default
evaluated object : SystemLink.ObjectFile := objectOf readObject
evaluated shared : SystemLink.SharedFile := libraryOf readLibrary
theorem reads_object_ : SystemLink.ObjectFile.read "m.o" caller = .ok object := by rw [← mo_is,readObject_is,← object_is]; rfl
theorem reads_library : SystemLink.SharedFile.read "l.so" "l.so" library = .ok shared := by rw [← so_is,readLibrary_is,← shared_is]; rfl
end SystemImport
