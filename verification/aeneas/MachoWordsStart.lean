import MachoWordsHandlers
import ParseRun

/-! Bald starts with the settings that the Lean linker starts with. -/
open Aeneas Aeneas.Std Result
namespace bald_args_macho_words
open RustText
open bald_args_state bald_args_common bald_args_macho
open bald_args_parse_macho.dylib_versions (DylibVersions)
set_option linter.unusedSimpArgs false
set_option maxRecDepth 8000
variable {σ : Type} [Foreign σ]

/-- The parser makes these states, and says that the command is one for ld64. Other changes before the first word are to
parts that `Means` doesn't speak of. -/
theorem start_ok {input : InputState} {common c : CommonState (σ := σ)} {link : ElfLinkState} {dynamic : ElfDynamicState (σ := σ)} {macho : MachoArgs (σ := σ)} {versions : DylibVersions}
    (h1 : InputState.Insts.CoreDefaultDefault.default = ok input) (h2 : CommonState.Insts.CoreDefaultDefault.default = ok common)
    (h4 : ElfDynamicState.Insts.CoreDefaultDefault.default = ok dynamic) (h5 : MachoArgs.Insts.CoreDefaultDefault.default = ok macho)
    (h6 : bald_args_parse_macho.dylib_versions.DylibVersions.Insts.CoreDefaultDefault.default = ok versions) (args : c.args = common.args) (mode : c.mode = common.mode) :
    Means { macho with ld64_syntax := true } ⟨input,c,link,dynamic,{ macho with ld64_syntax := true },versions⟩ {} := by
  have empty (α : Type) : alloc.vec.Vec.Insts.CoreDefaultDefault.default α = ok (.new α) := rfl
  have none_ (α : Type) : core.option.Option.Insts.CoreDefaultDefault.default α = ok (none : Option α) := rfl
  have no : core.default.DefaultBool.default = ok false := rfl
  have text : Text (toStr "a.out") "a.out" := text_iff.mpr (toStr_bytes _ _)
  simp [InputState.Insts.CoreDefaultDefault.default,empty,none_,no,bald_native_argv.Parse.Insts.CoreDefaultDefault.default,
    bald_args_brackets.InputGroups.Insts.CoreDefaultDefault.default,bald_args_brackets.InputGroups.new,
    bald_args_brackets.LldBrackets.Insts.CoreDefaultDefault.default,bald_args_brackets.Position.Insts.CoreDefaultDefault.default] at h1
  simp [CommonState.Insts.CoreDefaultDefault.default,empty,none_,no,text.path,bald_args_common.CommonArgs.Insts.CoreDefaultDefault.default,
    bald_args_common.EntryPoint.Insts.CoreDefaultDefault.default,bald_args_output_mode.OutputMode.Insts.CoreDefaultDefault.default,bald_args_output_mode.OutputMode.new,
    bald_args_output_mode.Requests.Insts.CoreDefaultDefault.default] at h2
  simp [ElfDynamicState.Insts.CoreDefaultDefault.default,empty,none_,no,bald_args_elf.DynamicArgs.Insts.CoreDefaultDefault.default] at h4
  simp [MachoArgs.Insts.CoreDefaultDefault.default,empty,none_,no,bald_args_macho.UndefinedTreatment.Insts.CoreDefaultDefault.default,
    bald_args_macho.PlatformOptions.Insts.CoreDefaultDefault.default,bald_args_macho.option_policy.NegatableRefusals.Insts.CoreDefaultDefault.default] at h5
  simp [DylibVersions.Insts.CoreDefaultDefault.default,none_,bald_args_parse_macho.dylib_versions.Fields.Insts.CoreDefaultDefault.default] at h6
  peel h1 with a1 b1
  obtain rfl := given h1
  peel h2 with a2 b2
  peel h2 with a3 b3
  peel h2 with a4 b4
  peel h2 with a5 b5
  peel h2 with a6 b6
  peel h2 with a7 b7
  peel h2 with a8 b8
  obtain rfl := given h2
  peel h4 with a9 b9
  obtain rfl := given h4
  -- A shift takes one step more without overflow checks.
  repeat (replace h5 := ParseRun.bind_ok.mp h5; obtain ⟨_,_,h5⟩ := h5)
  obtain rfl := given h5
  subst h6
  obtain ⟨c1,c2,c3,c4,_⟩ := c
  subst args mode
  clear h1 h2 h4 h5
  exact {
    native := rfl
    plain := ⟨rfl,rfl,rfl,by simp [bald_args_brackets.InputGroups.lazy,bald_args_brackets.Position.lazy],by simp [bald_args_brackets.InputGroups.operand_group,bald_args_brackets.InputGroups.lazy,bald_args_brackets.Position.lazy,bald_args_brackets.InputGroups.group,bald_args_brackets.InputGroups.grouped]⟩
    syntax_ := rfl
    rest := rfl
    arch := rfl
    platform := ⟨rfl,rfl,rfl,rfl⟩
    kind := ⟨rfl,rfl,(by intro k; cases k),rfl⟩
    output := rfl
    size := rfl
    requests := by intro n x r h; cases h
    early := ⟨(by intro i m; cases m),(by intro i m; cases m)⟩
    hidden := rfl
    roots := rfl
    libraries := rfl
    frameworks := rfl
    bare := rfl
    entry := rfl
    wanted := .nil
    lookup := rfl
    dynamic := rfl
    loader := rfl
    install := rfl
    later := ⟨rfl,rfl⟩
    versions := ⟨_,rfl,rfl,rfl⟩
    runpaths := rfl
    client := rfl
    collect := rfl
    collectLibraries := rfl
    all := rfl
    stripDebug := rfl
    stripLocals := rfl
    exported := ⟨⟨rfl,rfl⟩,rfl⟩
    unexported := ⟨rfl,rfl⟩
    reexported := ⟨rfl,rfl⟩
    aliases := by intro texts lists f h; cases f; cases h; exact .nil
    padding := rfl
    longNames := rfl
    chains := rfl
    signed := rfl
    stack := rfl
    strippable := rfl
    offering := rfl
    dylibsFirst := rfl
    objc := rfl
    swift := rfl
    umbrellas := rfl
    smallStubs := rfl }
#print axioms start_ok
end bald_args_macho_words
