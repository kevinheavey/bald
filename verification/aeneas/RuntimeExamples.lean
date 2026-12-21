import RuntimeCases

open Aeneas Aeneas.Std kind kind.policy_input runtime Wasm.RuntimeCases

#guard see (runtime_cmd base false) == some true
#guard see (runtime_cmd base true) == some false
#guard see (runtime_cmd {base with module := {base.module with kind := .Shared}} false) == some false
#guard see (runtime_cmd
  {base with module := {base.module with entry := some (.Borrowed (toStr "__wasm_call_ctors"))}}
  false) == some false

#guard see (runtime_custom strict (toStr ".llvmbc.extra")) == some true
#guard see (runtime_custom strict (toStr ".llvmbc")) == some false
#guard see (runtime_custom strict (toStr ".debug_")) == some false
#guard see (runtime_custom strict (toStr ".debug_long_name_λ")) == some false
#guard see (runtime_metadata strict (toStr "Δ")) == some false
#guard see (runtime_metadata strict (toStr "δx")) == some false
#guard see (runtime_metadata base (toStr "Δ")) == some true

#guard (see (runtime_abi coop 6#usize)).isNone
#guard (install .Shared).map (·.export_dynamic) == some true
#guard (install .Executable).map (·.export_dynamic) == some false
