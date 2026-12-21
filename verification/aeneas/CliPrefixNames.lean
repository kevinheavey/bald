import CliPrefix.Funs
import CliText

/-! GNU's emulation-specific prefix tables and the spellings that
can take precedence over an option from another grammar. -/
open Aeneas Aeneas.Std Result CliText CliPrefix
namespace CliAbbrev

attribute [local implicit_reducible] Str
set_option maxHeartbeats 1800000

abbrev Target := EmulationOptions

def owners : List (Str × Target) :=
  [(toStr "relax-gp", .Riscv), (toStr "no-relax-gp", .Riscv),
   (toStr "check-uleb128", .Riscv), (toStr "no-check-uleb128", .Riscv),
   (toStr "ld-generated-unwind-info", .X86), (toStr "no-ld-generated-unwind-info", .X86),
   (toStr "fix-cortex-a53-835769", .Arm), (toStr "fix-cortex-a53-843419", .Arm),
   (toStr "no-apply-dynamic-relocs", .Arm), (toStr "no-enum-size-warning", .Arm),
   (toStr "no-wchar-size-warning", .Arm), (toStr "pic-veneer", .Arm),
   (toStr "stub-group-size", .Arm)]

def owner (w : Str) : List (Str × Target) → Option Target
  | [] => none
  | (k,v) :: rest => if w = k then some v else owner w rest

private theorem branch {α : Type} {p : Prop} [Decidable p] (a b : α) :
    ok (if p then a else b) = (if p then ok a else ok b) := by split <;> rfl

theorem ownership (w : Str) : emulation_option w = ok (owner w owners) := by
  simp only [emulation_option, core.str.traits.PartialEqStr.eq, bind_ok, decide_eq_true_eq,
    owners, owner, branch]

def allowed : Option Target → Target → Bool
  | none, _ => true
  | some .Arm, .Arm | some .Arm, .Unknown | some .X86, .X86 | some .X86, .Unknown => true
  | some .Riscv, .Riscv | some .Other, .Other | some .Unknown, .Unknown => true
  | _, _ => false

theorem visible (w : Str) (target : Target) :
    eligible w target = ok (allowed (owner w owners) target) := by
  rw [eligible, ownership, bind_ok]
  cases owner w owners with
  | none => rfl
  | some own =>
    cases own <;> cases target <;>
      simp [allowed, EmulationOptions.Insts.CoreCmpPartialEqEmulationOptions.eq,
        Discriminant.read_discriminant, EmulationOptions.read_discriminant]

def collisions : List Str :=
  [toStr "-U", toStr "--U", toStr "-Q", toStr "--Q", toStr "-export", toStr "--export",
   toStr "--dll", toStr "-dll", toStr "--map", toStr "--arch"]

def collision (w : Str) : Bool :=
  decide (w ∈ collisions) || (bytes (toStr "--arch=")).isPrefixOf (bytes w)

theorem foreign (w : Str) : gnu_prefix_collision w = ok (collision w) := by
  simp only [gnu_prefix_collision, core.str.traits.PartialEqStr.eq, bind_ok, decide_eq_true_eq,
    starts, collision, collisions, List.mem_cons, List.not_mem_nil, or_false]
  split_ifs <;> simp_all

end CliAbbrev
