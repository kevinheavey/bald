module
public import CliInputs
@[expose] public section
open Aeneas Aeneas.Std

/-! Paths and transport are platform-dependent. Quantify over their types,
and the decoder (including its error state). Use the existing group type. -/
namespace CliTail

class Platform (model : outParam Type) where
  Path : Type
  Decoder : Type
  decode : Decoder → Str → core.result.Result (Option Path) String × Decoder

variable {σ : Type} [Platform σ]
abbrev std.path.PathBuf := Platform.Path
abbrev bald_args_brackets.InputGroups := _root_.bald_args_state.bald_args_brackets.InputGroups
abbrev bald_native_argv.Parse := Platform.Decoder

end CliTail
