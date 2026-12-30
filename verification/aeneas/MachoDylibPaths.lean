import MachoDylibRead

/-! **The run paths of a dylib.** Bald reads them when it looks for a library that a dylib passes on. -/
set_option linter.unusedSectionVars false
open Aeneas Aeneas.Std Result ControlFlow bald_macho_dylib
open MachoLink MachoLink.Read MachoLink.Bald
namespace MachoDylibPaths
open ParseRun MachoInput MachoDylibCommands MachoDylibRead
open LinkBytes (bytes)
variable {σ : Type} [Foreign σ] [Calls σ]
#check @command_text_ok
#check @run_path
#check @run_paths_loop.body
end MachoDylibPaths
