module
public import CliTail.Types
@[expose] public section
open Aeneas Aeneas.Std Result

namespace CliTail

def alloc.string.String.Insts.CoreBorrowBorrowStr.borrow (s : String) : Result Str :=
  if h : s.toByteArray.size ≤ Std.U32.max then ok (toStr s h) else fail .maximumSizeExceeded

def Str.Insts.AllocBorrowToOwnedString.to_owned :=
  Aeneas.Std.alloc.string.String.Insts.CoreConvertFromShared0Str.from

def alloc.borrow.CowAStrString.Insts.CoreConvertFromSharedAStr.from (s : Str) :
    Result (alloc.borrow.Cow Str String) := ok (.Borrowed s)

variable {σ : Type} [Platform σ]

def bald_args_brackets.InputGroups.lazy := _root_.bald_args_state.bald_args_brackets.InputGroups.lazy
def bald_args_brackets.InputGroups.operand_group :=
  _root_.bald_args_state.bald_args_brackets.InputGroups.operand_group
def bald_native_argv.Parse.operand (p : Platform.Decoder) (w : Str) := ok (Platform.decode p w)

end CliTail
