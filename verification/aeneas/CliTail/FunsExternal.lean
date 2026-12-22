module
public import CliTail.Types
@[expose] public section
open Aeneas Aeneas.Std Result

namespace CliTail

variable {σ : Type} [Platform σ]

def bald_args_brackets.InputGroups.lazy := _root_.bald_args_state.bald_args_brackets.InputGroups.lazy
def bald_args_brackets.InputGroups.operand_group :=
  _root_.bald_args_state.bald_args_brackets.InputGroups.operand_group
def bald_native_argv.Parse.operand (p : Platform.Decoder) (w : Str) := ok (Platform.decode p w)

end CliTail
