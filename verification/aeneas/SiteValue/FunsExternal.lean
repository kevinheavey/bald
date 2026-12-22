module
public import SiteValue.Types
@[expose] public section

/-! Error construction is outside the successful
symbol read. Every such operation fails if evaluated. -/
open Aeneas Aeneas.Std Result
namespace bald_output_apply_merge
set_option linter.concreteInstances false

def bald_error.resolution {T : Type} (_ : core.convert.Into T String) (_ : T) :
    Result anyhow.Error := fail .panic

def bald_input_types.ObjectFile.impl.sym_name (_ : bald_input_types.ObjectFile) (_ : bald_elf_abi.Sym) :
    Result (Slice Std.U8) := fail .panic

end bald_output_apply_merge
