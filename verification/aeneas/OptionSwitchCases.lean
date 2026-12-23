import ArgsZSwitches

/-! Two keywords in a row. -/
open Aeneas Aeneas.Std Result bald_args_z_switches
namespace OptionSwitchCases
open bald_args_state (ZOptions)

instance : Foreign Unit := ⟨Unit⟩
instance : Inhabited (@bald_args_unresolved.UnresolvedPolicy Unit _) := ⟨()⟩

deriving instance Inhabited for bald_args_elf.CetReport, bald_args_elf.CallNop, bald_args_elf.CetOptions, bald_args_elf.SymbolPolicy,
  bald_args_elf.ZFlags, bald_args_elf_formats.relocation_packing.PackingFormat, bald_args_common.MultipleDefinitions

def options : ZOptions := by
  constructor <;> exact default

/-- The options after some keywords, where an unknown one stops. -/
def after {α : Type} (keywords : List Str) (lld : Bool) (get : ZOptions → α) : Option α :=
  let run := keywords.foldlM (fun (z : ZOptions) keyword => do
    let p ← Switch.parse keyword lld
    match p with
    | some (s,on) => s.set z on
    | none => fail .panic) options
  match run.match with
  | .ok z => some (get z)
  | _ => none

def SwitchCombine := after [toStr "nocombreloc"] true (·.flags.no_combreloc)
def SwitchRela := after [toStr "rel",toStr "rela"] true (·.flags.dynamic_rela)
def SwitchCopy := (after [toStr "copyreloc"] true (·.flags.no_copy_reloc),after [toStr "copyreloc"] false (·.flags.no_copy_reloc))
def SwitchRelro := after [toStr "norelro"] true (·.relro_explicit)
def SwitchStack := after [toStr "execstack",toStr "noexecstack"] true (fun z => (z.execstack,z.flags.nognustack))

end OptionSwitchCases
