import DriverNativeSelector
import DriverNativeArgvControls

namespace LinkReference.Equivalence.DriverNativeSelector
open Aeneas Aeneas.Std Result DriverGnuDomain DriverNativeArgv
open DriverDriverEmulation (bfd unix_bfd)
open DriverPositiveExample

variable {σ : Type} [bald_args_types.Foreign σ]
variable {disk : CoreLink.Files} {args : List String}

theorem pairDomain (strip : Bool) : Domain PC.files (argv strip ["a.o","b.o"]) := by
  refine ⟨strip, ["a.o","b.o"], rfl, by decide, by decide, ?_⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, rfl, PC.first, by kernel_rfl, caller⟩
  · exact ⟨by decide +kernel, by decide +kernel, rfl, LinkShared.second, by kernel_rfl, callee⟩

theorem pcPair (strip : Bool) (word : Word) :
    select (DriverNativeArgv.link word (fun _ => none) () ((argv strip ["a.o","b.o"]).map encode)
      bfd false none ()) =
      ok (⟨some bfd, line (pairDomain strip), false, none, true, ["LDEMULATION"],
          ⟨false, [], 0⟩, (), true, some false, some none, some ()⟩, .Gnu, false, true) :=
  linkSelected (pairDomain strip) word _ rfl _ _ _

private theorem unique {xs : List Str} {left bs : List String}
    (a : List.Forall₂ DriverDriverEmulation.Word xs left)
    (b : List.Forall₂ DriverDriverEmulation.Word xs bs) : left = bs := by
  induction a generalizing bs with
  | nil => cases b; rfl
  | cons head _ ih =>
    cases b with
    | cons other tail =>
      have eq := head.symm.trans other
      simp only [ok.injEq] at eq
      rw [eq, ih tail]

theorem noMismatch (h : Domain disk args) {other : List String} (different : args ≠ other) :
    ¬ List.Forall₂ DriverDriverEmulation.Word (line h).val other :=
  fun bad => different (unique (raw h) bad)

theorem swapped (strip : Bool) :
    ¬ List.Forall₂ DriverDriverEmulation.Word (line (pairDomain strip)).val
      (argv strip ["b.o","a.o"]) :=
  noMismatch (pairDomain strip) (by cases strip <;> decide)

/-- Identical words and absent environment, but ld skips the read. -/
theorem changedName (word : Word) :
    options word (fun _ => none) () ((argv false ["a.o"]).map encode) (some (toStr "ld").val) ≠
    options word (fun _ => none) () ((argv false ["a.o"]).map encode) (some bfd) := by
  unfold bfd
  rw [direct unix_bfd callerOnly word _ rfl]
  intro same
  have eq := (changedProgram word (fun _ => none)).symm.trans same
  simp only [ok.injEq] at eq
  cases congrArg Cut.reads eq

private theorem quiet {xs : Slice Str} (h : Domain disk args)
    (texts : List.Forall₂ DriverDriverEmulation.Word xs.val args) :
    ∀ w ∈ xs.val, DriverDriverEmulation.Quiet w := by
  obtain ⟨strip, ps, rfl, _, _, direct⟩ := h
  intro w hw
  exact (DriverDriverEmulation.words (line := xs) (strip := strip) (paths := ps)
    (fun p m => (direct p m).1) texts w hw).2

/-- A real environment hit changes both the parser and the GNU flag. -/
theorem peOverride {δ ρ : Type} (h : Domain disk args) (word : Word)
    (env : String → Option Str) (present : env "LDEMULATION" = some (toStr "i386pe"))
    (diag : δ) (banner : Option String) (rejected : ρ) :
    select (DriverNativeArgv.link word env diag (args.map encode) bfd false banner rejected) =
      ok (⟨some bfd, line h, false, some (toStr "i386pe"), true, ["LDEMULATION"],
          ⟨false, [], 0⟩, diag, true, some false, some banner, some rejected⟩,
          .GnuPe .I386, false, false) := by
  have em := (DriverDriverEmulation.environment (args := line h)
    (quiet (xs := line h) h (raw h))).1
  have pe := DriverDriverSelect.pe_launch unix_bfd (line h) false _ em
  unfold bfd
  rw [select, DriverNativeArgv.link, handoff unix_bfd h, present, bind_ok]
  simp only [pe, bind_ok, parseFlags, project, bald_args_pe_gnu.ParserDriver.grammar,
    bald_args_pe_gnu.ParserDriver.lld_semantics]
  rfl

#print axioms pairDomain
#print axioms pcPair
#print axioms noMismatch
#print axioms swapped
#print axioms changedName
#print axioms peOverride
end LinkReference.Equivalence.DriverNativeSelector
