import DriverNoInterpreter
import TablesStageProofs

/-! The loader premise of Case.Given. With no tags, a static
executable need not represent any requested names in its file. -/
namespace DriverNoInterpreter
open SystemLink SystemLink.Meaning

variable {c : Case}

theorem Launch.directory_eq (h : Launch c) :
    c.directory = (c.view.tags.isEmpty || c.named) := by
  simp [Case.directory,Case.named,Options.fileType,Options.static,h.exec,h.noLoader,h.kind,h.interp]

theorem Launch.loader (h : Launch c) (present : c.view.tags ≠ []) :
    c.directory = c.named := by
  simp [h.directory_eq,present]

end DriverNoInterpreter
