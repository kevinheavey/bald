import ElfPartialPolicy

/-! Make both partial-link checks refuse. An executable must succeed
regardless. The mutation enters the refusing format check. -/
open Aeneas Aeneas.Std Result bald_elf_partial_policy
namespace DriverPostPolicyCases
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

scoped instance : Foreign Unit :=
  ⟨Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,
   Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit⟩

scoped instance : Calls Unit :=
  ⟨fun _ _ => ok (.Err ()), fun _ _ _ => ok (.Err ())⟩

local macro "unusedFields" : tactic => `(tactic| repeat' first
  | exact () | exact default | constructor!)

def seed : bald_args_elf.LinkArgs (σ := Unit) := by unusedFields

def names : bald_resolve_types.Resolution (σ := Unit) :=
  { (by unusedFields : bald_resolve_types.Resolution (σ := Unit)) with
    globals := .from [()] (by simp; scalar_tac)
    file_globals := .from [Slice.from [()] (by simp; scalar_tac)] (by simp; scalar_tac) }

def accepts (k : bald_args_elf.OutputKind) : Bool :=
  match (validate {seed with elf.output_kind := k} names (Slice.from [] (by simp)) .X86_64).match with
  | .ok (.Ok _) => true
  | _ => false

def PostPolicyExec := accepts .Executable
end DriverPostPolicyCases
