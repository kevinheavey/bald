module
public import ScriptOperators.Types
@[expose] public section
open Aeneas Aeneas.Std Result

def bald_error.Diagnostic.invalid_input_cause {T : Type _}
    (_ : core.error.Error T) (_ : T) : Result bald_error.Diagnostic := ok .zeroDivisor

def bald_error.Diagnostic.Insts.CoreConvertFromShared0Str.from
    (_ : Str) : Result bald_error.Diagnostic := ok .badAlignment
