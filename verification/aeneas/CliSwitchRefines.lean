import ElfMode

/-! Exact membership in the canonical link-mode vocabulary, after driver
normalization. A non-member is left for the next parser. -/
open Aeneas Aeneas.Std Result bald_args_parse_a.bald_args_spelling.link_mode
namespace CliSwitch.Extracted

def catalogue : List (Str × LinkMode) :=
  [(toStr "-static", .Static), (toStr "--static", .Static),
   (toStr "-Bstatic", .Archive), (toStr "-dn", .Archive), (toStr "-non_shared", .Archive),
   (toStr "-Bdynamic", .Dynamic), (toStr "-dy", .Dynamic), (toStr "-call_shared", .Dynamic),
   (toStr "-pie", .Pie), (toStr "--pic-executable", .Pie),
   (toStr "-no-pie", .Executable), (toStr "--no-pie", .Executable),
   (toStr "-nopie", .Executable), (toStr "--nopie", .Executable),
   (toStr "-shared", .Shared false), (toStr "--shared", .Shared false),
   (toStr "-Bshareable", .Shared false), (toStr "--dll", .Shared true),
   (toStr "-r", .Relocatable false), (toStr "--relocatable", .Relocatable false),
   (toStr "-i", .Relocatable false), (toStr "-Ur", .Relocatable true)]

def lookup (w : Str) : List (Str × LinkMode) → Option LinkMode
  | [] => none
  | (key, tag) :: rest => if w = key then some tag else lookup w rest

private theorem distribute {p : Prop} [Decidable p] (a b : Option LinkMode) :
    ok (if p then a else b) = (if p then ok a else ok b) := by
  split <;> rfl

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem classify (w : Str) : LinkMode.parse w = ok (lookup w catalogue) := by
  simp only [LinkMode.parse, core.str.traits.PartialEqStr.eq, bind_ok,
    decide_eq_true_eq, catalogue, lookup, distribute]

private theorem absent (w : Str) (entries : List (Str × LinkMode)) :
    lookup w entries = none ↔ w ∉ entries.map Prod.fst := by
  induction entries with
  | nil => simp [lookup]
  | cons entry entries ih =>
    rcases entry with ⟨key, tag⟩
    by_cases h : w = key <;> simp [lookup, ih, h]

theorem unrecognized (w : Str) : LinkMode.parse w = ok none ↔ w ∉ catalogue.map Prod.fst := by
  rw [classify, ← absent]
  simp

end CliSwitch.Extracted
