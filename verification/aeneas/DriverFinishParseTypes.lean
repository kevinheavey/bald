import Args
import ArgsPeGnu

/-! Data crossing the two MIR windows in bald-args. The ELF extraction keeps
PeArgs abstract. Its lld_link field is read through a projection supplied
alongside the state. The driver queries use the args-pe-gnu extraction. -/
namespace LinkReference.Equivalence.DriverFinishParse
open Aeneas Aeneas.Std bald_args

abbrev Driver := bald_args_pe_gnu.ParserDriver

/-- steps::Steps at the mutable Rest borrow. D and H carry the diagnostics
handle and incremental hints intact. The outer option distinguishes no
borrow from a borrowed slot whose current contents may be empty. -/
structure Steps (D H J : Type) where
  diagnostics : D
  driver : Driver
  incremental : H
  rejected : Option (Option J)

/-- The named fields of bald_args_types::Args assembled by finish_parse.
All five payloads have their types from the translation of Finished. -/
structure Args (σ : Type) [Foreign σ] where
  driver : Driver
  relink_ignored_args : bald_args_common.IgnoredArgs
  common : bald_args_common.CommonArgs
  elf : bald_args_elf.ElfArgs (σ := σ)
  macho : bald_args_macho.MachoArgs
  pe : bald_args_pe.PeArgs (σ := σ)

abbrev Flow (σ : Type) [Foreign σ] := core.ops.control_flow.ControlFlow String (Args σ)

end LinkReference.Equivalence.DriverFinishParse
