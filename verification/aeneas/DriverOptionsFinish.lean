import DriverOptionsFinishMir

/-! The state retained on both Ok and Err of the two finish_options calls.
The error callback stands for the subsequent formatting call, including
the two flags captured by map_err. -/
namespace DriverOptionsFinish
open Aeneas Aeneas.Std Result bald_args
open bald_args_output_mode (OutputMode)

variable {σ ε : Type} [Foreign σ] (ops : Roots) (error : PS σ → Bool → Bool → Str → ε)
  (pe linking : Bool) {s : PS σ}

theorem emptyRoots {m : bald_args_macho.MachoArgs} (h : m.syslibroot.val = []) :
    syslibroots ops m = m := by
  unfold syslibroots
  cases m.platform.source <;> simp [h]

theorem noDirs {i : bald_args_state.InputState} (h : i.default_dirlist = none) :
    dirlist i = ok i := by
  simp only [dirlist,h]
  rw [← h]

/-- The assignments copy the common gold flag even when it was different
from the optimization setting. There is no change to either strip flag. -/
def written (s : PS σ) : PS σ :=
  {s with optimization.args.gold := s.common.gold}

structure Ordinary (s : PS σ) : Prop where
  roots : s.macho.syslibroot.val = []
  syntaxOff : s.macho.ld64_syntax = false
  output : s.macho.output_option = none
  dirs : s.input.default_dirlist = none

theorem checkedMode (g : bald_args_output_mode.Gnu) :
    OutputMode.check_shared_pie (.Gnu g) false = ok (.Ok ()) := by
  simp [OutputMode.check_shared_pie,OutputMode.lld]

theorem executable (h : Ordinary s) (mode : s.common.mode = .Gnu (.Executable false)) :
    finishState ops s = ok (.Ok (),written s) := by
  simp only [finishState,emptyRoots ops h.roots,step1,h.syntaxOff,step2,h.output,
    Option.isSome_none,step9,mode,checkedMode,step14,noDirs h.dirs,bind_ok,
    Bool.false_eq_true,↓reduceIte,step15]
  simp [OutputMode.relocatable,OutputMode.requests,bald_args_output_mode.Gnu.kind,
    bald_args_elf.OutputKind.is_shared,bald_args_elf.OutputKind.is_pie,bald_args_elf.OutputKind.is_relocatable,
    step35,written]

theorem success (h : Ordinary s) (mode : s.common.mode = .Gnu (.Executable false)) :
    finishOptions ops error s pe linking = ok (.Ok (),written s) := by
  rw [finishOptions,executable ops h mode,bind_ok]
  rfl

/-- With -r, GNU additionally clears the GDB index request but leaves
the strip flags alone. This is the non-LLD successor of the gold copy. -/
theorem relocatable (h : Ordinary s) (mode : s.common.mode = .Gnu (.Relocatable false)) :
    finishOptions ops error s pe linking =
      ok (.Ok (),{written s with diagnostics.args.gdb_index := false}) := by
  simp only [finishOptions,finishState,emptyRoots ops h.roots,step1,h.syntaxOff,step2,h.output,
    Option.isSome_none,step9,mode,checkedMode,step14,noDirs h.dirs,bind_ok,
    Bool.false_eq_true,↓reduceIte,step15,step17]
  simp [OutputMode.relocatable,OutputMode.requests,bald_args_output_mode.Gnu.kind,
    bald_args_elf.OutputKind.is_shared,bald_args_elf.OutputKind.is_pie,bald_args_elf.OutputKind.is_relocatable,
    OutputMode.lld,
    step34,step35,written]

/-- A conflicting LLD request is refused before taking the directory
list or writing gold. Even here the earlier Mach-O update is visible. -/
theorem conflict (syntaxOff : s.macho.ld64_syntax = false) (output : s.macho.output_option = none)
    (mode : s.common.mode = .Lld ⟨true,true,false⟩) :
    let t := {s with macho := syslibroots ops s.macho}
    finishOptions ops error s pe linking =
      ok (.Err (error t pe linking (toStr "-shared and -pie may not be used together")),t) := by
  have ld : (syslibroots ops s.macho).ld64_syntax = false ∧
      (syslibroots ops s.macho).output_option = none := by
    unfold syslibroots
    cases s.macho.platform.source <;> simp only <;> (try split_ifs) <;>
      first | exact ⟨syntaxOff,output⟩ | split <;> exact ⟨syntaxOff,output⟩
  simp only [finishOptions,finishState,step1,ld.1,step2,ld.2,Option.isSome_none,
    Bool.false_eq_true,↓reduceIte,step9,mode]
  simp [OutputMode.check_shared_pie,OutputMode.lld,OutputMode.shared,OutputMode.pie,OutputMode.requests]

#print axioms emptyRoots
#print axioms noDirs
#print axioms checkedMode
#print axioms executable
#print axioms success
#print axioms relocatable
#print axioms conflict
end DriverOptionsFinish
