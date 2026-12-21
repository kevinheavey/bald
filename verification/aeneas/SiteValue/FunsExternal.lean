module
public import SiteValue.Types
@[expose] public section

/-! Formatting and error construction are outside the successful
symbol read. Every such operation fails if evaluated. -/
open Aeneas Aeneas.Std Result
namespace bald_output_apply_merge
set_option linter.concreteInstances false

abbrev FormatResult := Result (core.result.Result Unit core.fmt.Error × core.fmt.Formatter)

def Shared0T.Insts.CoreFmtDisplay.fmt {T : Type} (_ : core.fmt.Display T)
    (_ : T) (_ : core.fmt.Formatter) : FormatResult := fail .panic

def Str.Insts.CoreFmtDisplay.fmt (_ : Str) (_ : core.fmt.Formatter) :
    FormatResult := fail .panic

def alloc.borrow.Cow.Insts.CoreFmtDisplay.fmt {B C : Type} (_ : core.fmt.Display B)
    (_ : alloc.borrow.ToOwned B C) (_ : core.fmt.Display C)
    (_ : alloc.borrow.Cow B C) (_ : core.fmt.Formatter) : FormatResult := fail .panic

def alloc.fmt.format (_ : core.fmt.Arguments) : Result String := fail .panic
def alloc.string.String.Insts.CoreBorrowBorrowStr.borrow (_ : String) : Result Str := fail .panic
def Str.Insts.AllocBorrowToOwnedString.to_owned (_ : Str) : Result String := fail .panic

def alloc.string.String.impl.from_utf8_lossy (_ : Slice Std.U8) :
    Result (alloc.borrow.Cow Str String) := fail .panic

def alloc.string.String.Insts.CoreFmtDisplay.fmt (_ : String) (_ : core.fmt.Formatter) :
    FormatResult := fail .panic

def bald_error.resolution {T : Type} (_ : core.convert.Into T String) (_ : T) :
    Result anyhow.Error := fail .panic

def bald_input_types.ObjectFile.impl.sym_name (_ : bald_input_types.ObjectFile) (_ : bald_elf_abi.Sym) :
    Result (Slice Std.U8) := fail .panic

end bald_output_apply_merge
