module
public import CliWorkers.Types
public import CliCommon
@[expose] public section
open Aeneas Aeneas.Std

/-! Reuse the extracted cursor and numeric claim. The dictionary for passing
the claim as a function item just applies its argument to the lookahead. -/
def bald_args_threads.P.Insts.CoreOpsFunctionFnOnceTupleShared0StrOptionShared0Str.call_once
    (claim : Str → Result (Option Str)) (word : Str) := claim word
