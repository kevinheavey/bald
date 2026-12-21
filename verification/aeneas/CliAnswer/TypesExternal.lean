module
public import CliLimit.Types
public import CliScan
@[expose] public section

namespace CliAnswer

/-- A sysroot is passed through unchanged. It can have any platform representation. -/
class Paths (model : outParam Type) where
  Path : Type

variable {π : Type} [Paths π]
abbrev std.path.PathBuf := Paths.Path

abbrev bald_args_state.CoffLimit := CliLimit.bald_args_state.CoffLimit
abbrev bald_driver_options.scan.Options := _root_.bald_driver_options.scan.Options

end CliAnswer
