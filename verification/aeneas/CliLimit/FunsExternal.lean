module
public import CliLimit.Types
public import CliWorkers.Funs
@[expose] public section

/-- Use the same translated unsigned parser for job counts and signed limits. -/
def CliLimit.bald_args_spelling.numbers.llvm_unsigned :=
  bald_args_threads.bald_args_spelling.numbers.llvm_unsigned
