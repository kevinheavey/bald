import ArgsParseA

/-! Changes to the kind of output that come from a format or a platform rather than from `-shared`, `-pie` or `-r`. -/
open Aeneas Aeneas.Std Result
namespace bald_args_parse_a
open bald_args_output_mode bald_args_elf bald_args_plain
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {σ : Type} [Foreign σ]

/-- What can be read back from the requests: shared, position-independent, partial, and whether `-shared` ever came. -/
structure Seen where
  lld : Bool
  shared : Bool
  pie : Bool
  relocatable : Bool
  history : Bool

def seen : OutputMode → Seen
  | .Gnu (.Executable h) => ⟨false,false,false,false,h⟩
  | .Gnu (.Pie h) => ⟨false,false,true,false,h⟩
  | .Gnu .Shared => ⟨false,true,false,false,true⟩
  | .Gnu (.Relocatable h) => ⟨false,false,false,true,h⟩
  | .Lld r => ⟨true,r.shared,r.pie,r.relocatable,r.shared⟩
  | .GnuPlatform p => ⟨false,p.requests.shared,p.requests.pie,p.requests.relocatable,p.saw_shared⟩
  | .LldPlatform p => ⟨true,p.requests.shared,p.requests.pie,p.requests.relocatable,p.saw_shared⟩

theorem seen_exact (m : OutputMode) :
    OutputMode.lld m = ok (seen m).lld ∧ OutputMode.shared m = ok (seen m).shared ∧ OutputMode.pie m = ok (seen m).pie ∧
      OutputMode.relocatable m = ok (seen m).relocatable ∧ OutputMode.saw_shared m = ok (seen m).history := by
  rcases m with (_ | _ | _ | _) | _ | _ | _ <;>
    simp [OutputMode.lld,OutputMode.shared,OutputMode.pie,OutputMode.relocatable,OutputMode.saw_shared,OutputMode.requests,
      Gnu.kind,Gnu.was_shared,OutputKind.is_shared,OutputKind.is_pie,OutputKind.is_relocatable,seen]

/-- From any state: gold's switch clears only `-pie`, a DLL or dylib switch sets only sharedness, a Mach-O kind also ends a
partial link, and a raw GNU output keeps only `-r`. None of them counts as an ELF `-shared`. -/
theorem platform_changes (m : OutputMode) (shared : Bool) :
    (∃ m', OutputMode.clear_pie m = ok m' ∧ seen m' = { seen m with pie := false }) ∧
    (∃ m', OutputMode.set_platform_shared shared m = ok m' ∧ seen m' = { seen m with shared }) ∧
    (∃ m', OutputMode.set_macho_output m shared = ok m' ∧ seen m' = { seen m with shared, relocatable := false }) ∧
    (∃ m', OutputMode.suppress_dynamic m = ok m' ∧
      ((seen m).lld = false → seen m' = { seen m with shared := false, pie := false })) := by
  rcases m with (_ | _ | _ | _) | _ | _ | _ <;>
    simp [OutputMode.clear_pie,OutputMode.set_platform_shared,OutputMode.set_macho_output,OutputMode.suppress_dynamic,
      OutputMode.platform,OutputMode.lld,OutputMode.saw_shared,OutputMode.requests,
      Gnu.kind,Gnu.was_shared,OutputKind.is_shared,OutputKind.is_pie,OutputKind.is_relocatable,seen]

/-- The final kind. A dylib may ask for `-pie`, an ELF library under LLD may not, and nothing combines with `-r`. -/
theorem resolved (m : OutputMode) (macho : Bool) :
    OutputMode.resolve m macho = ok (
      if (seen m).lld && !macho && (seen m).shared && (seen m).pie then
        .Err (toStr "-shared and -pie may not be used together")
      else if (seen m).relocatable then
        if (seen m).shared || (seen m).pie then .Err (toStr "-r cannot be combined with -shared or -pie") else .Ok .Relocatable
      else .Ok (if (seen m).shared then .Shared else if (seen m).pie then .Pie else .Executable)) := by
  rcases m with (_ | _ | _ | _) | ⟨⟨shared,pie,relocatable⟩,_⟩ | ⟨shared,pie,relocatable⟩ | ⟨⟨shared,pie,relocatable⟩,_⟩
  case Gnu.Executable | Gnu.Pie | Gnu.Shared | Gnu.Relocatable => simp [OutputMode.resolve,Gnu.kind,seen]
  all_goals
    cases shared <;> cases pie <;> cases relocatable <;> cases macho <;>
      simp [OutputMode.resolve,OutputMode.check_shared_pie,OutputMode.lld,OutputMode.shared,OutputMode.pie,OutputMode.requests,
        OutputKind.resolve,core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,seen]

open bald_args_spelling.link_mode (LinkMode) in
/-- Everything that an accepted switch changes, for any frontend and any earlier settings. The result says whether the switch
also acts as GNU's `-N`. Only `-static` for a Mach-O program ends a dylib. -/
theorem settle_exact (output : OutputMode) (s : link_mode.Settings) (c : link_mode.Context) (switch : LinkMode) :
    ∃ output', link_mode.settle output s c switch = ok (
        (switch matches .Relocatable _) && !((seen output).lld || c.macho || c.gnu_pe),output',
        { static_mode := s.static_mode || c.first && ((switch matches .Static) || (switch matches .Archive) && !(seen output).lld)
          link_static := match switch with
            | .Static | .Archive => true
            | .Dynamic => false
            | .Relocatable _ => s.link_static || !((seen output).lld || c.macho || c.gnu_pe)
            | _ => s.link_static
          static_executable := match switch with
            | .Static => !(seen output).relocatable
            | .Relocatable _ => false
            | _ => s.static_executable
          bundle := match switch with
            | .Static => s.bundle && !(c.macho && !(seen output).relocatable)
            | .Relocatable _ => s.bundle && !c.macho
            | _ => s.bundle
          no_pie := s.no_pie && !((switch matches .Pie) && c.macho)
          pie := s.pie || (switch matches .Pie)
          constructors := s.constructors || (switch matches .Relocatable true) }) ∧
      seen output' = { seen output with
        shared := (seen output).shared && !((switch matches .Static) && c.macho && !(seen output).relocatable) } := by
  obtain ⟨isLld,_,_,isPartial,_⟩ := seen_exact output
  obtain ⟨static_,search,executable,bundle,noPie,pie,constructors⟩ := s
  obtain ⟨macho,pe,first⟩ := c
  obtain ⟨changed,set,after⟩ := (platform_changes output false).2.1
  cases switch with
  | Static =>
    cases r : (seen output).relocatable <;> cases macho <;> rw [r] at isPartial <;>
      simp [link_mode.settle,isPartial,set,after,r] <;> rw [← r]
  | Relocatable u =>
    cases l : (seen output).lld <;> cases macho <;> cases pe <;> cases u <;> rw [l] at isLld <;>
      simp [link_mode.settle,isLld,l] <;> rw [← l]
  | Archive => cases l : (seen output).lld <;> rw [l] at isLld <;> cases first <;> simp [link_mode.settle,isLld,l] <;> rw [← l]
  | _ => simp [link_mode.settle]

#print axioms settle_exact
#print axioms platform_changes
#print axioms resolved
end bald_args_parse_a
