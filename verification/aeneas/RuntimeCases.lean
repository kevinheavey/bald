import Kind

/-! Independent executions for the Rust mutation checks. -/
open Aeneas Aeneas.Std Result kind kind.policy_input link runtime
namespace Wasm.RuntimeCases

def see {T : Type} (r : Result T) : Option T :=
  match r.match with
  | .ok v => some v
  | _ => none

def empty : alloc.vec.Vec String := .from [] (by simp)
def base : Options :=
  ⟨⟨.Executable,none,.Disabled,false⟩,.Keep,⟨[]⟩,.Single,empty,empty,false,false,empty,.Imported⟩
def ready : Interfaces := ⟨.PrivateDefinition,.Ready .Imported,.SharedMemory⟩
def install (k : OutputKind) :=
  see (runtime_install base ready ⟨k,true,none,.Keep,.Imported⟩ true ⟨none,none⟩)
def RtShared := (see (runtime_link ready none .None false)).map (·.shared_memory)
def RtGc := (install .Pie).bind fun o => (see (runtime_gc o)).map Prod.fst
def RtMerge := (install .Relocatable).map (·.module.merge_data_segments)
def RtDynamic := (install .RelocatableShared).map (·.export_dynamic)
def RtMode := (install .Pie).bind fun o => see o.pic
def RtReport := (install .Pie).bind fun o => (see (runtime_gc o)).map Prod.snd

def strict : Options := {base with sections := .StripAll false, keep_sections := ⟨["name","δ"]⟩}
def RtLlvm := see (runtime_custom strict (toStr ".llvmcmd"))
def RtDebug := see (runtime_custom strict (toStr ".debug"))
def RtKeep := see (runtime_metadata strict (toStr "δ"))

def ctors : alloc.vec.Vec String :=
  .from ["λ","__wasm_call_ctors"] (by simp only [List.length_cons,List.length_nil]; scalar_tac)
def RtEntry := see (runtime_cmd
  {base with module := {base.module with entry := some (.Owned "__wasm_call_ctors")}} false)
def RtOptional := see (runtime_cmd {base with export_if_defined := ctors} false)
def RtUndefined := see (runtime_cmd {base with undefined := ctors} false)
def RtExplicit := see (runtime_cmd {base with exports := ctors} false)
def RtBulk := see (runtime_cmd {base with export_dynamic := true,export_all := true} false)

def coop : Options :=
  { base with threading := .Cooperative, module := {base.module with kind := .Pie} }
def startup (g : SyntheticGlobal) :=
  see (runtime_start coop (Slice.from [(g,true)]
    (by simp only [List.length_cons,List.length_nil]; scalar_tac)))
def RtStartup := startup .TlsBase
def RtGlobal := startup .InitTlsBase
def RtIndex := (see (runtime_abi coop 5#usize)).map (·.1.val)
def RtBit := (see (runtime_abi coop 3#usize)).map (·.1.val)
def RtName := (see (runtime_abi coop 2#usize)).map (·.2.2.val.length)
def RtPic := (see (runtime_abi coop 1#usize)).map (·.2.1)
def RtThreads := (see (runtime_abi coop 3#usize)).map (·.2.1)

end Wasm.RuntimeCases
