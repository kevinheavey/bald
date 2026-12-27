import DriverResolutionStateBinder
import Control_bald_elf_common_policy
import Control_bald_resolve_dso_types

/-! Use scripts/aeneas-control.sh on both ULLBC crates with these selectors.

    elf-common-policy bounds bald_elf_common_policy::default_bounds
    resolve-dso-types provides bald_resolve_dso_types::apply_common_provides

Only interpret the short returns. Check the entire operation list of
each visited block, including the return block. A missing edge, extra
write, drop, unrecognised callee or exhausted budget gives no result.
The cold bodies remain separate obligations. -/
open Aeneas Aeneas.Std Result
namespace bald_undefined_diagnose.DriverBinderQuiet
open Aeneas.Control DriverResolutionState
open Control_bald_elf_common_policy Control_bald_resolve_dso_types
open bald_resolve_types (Resolution)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
variable {σ : Type} [Foreign σ]

abbrev Script (σ : Type) [Foreign σ] := bald_script_sections.Sections (σ := σ)
abbrev Predicate (σ : Type) [Foreign σ] := core.ops.function.FnOnce Unit (Script σ) Bool

/-- Argument 3 is a bool in both signatures. Argument 1 is either the
optional script or the mutable resolution. No symbols need to be read. -/
inductive Args (σ : Type) [Foreign σ] where
  | bounds (script : Option (Script σ)) (predicate : Predicate σ)
  | provides

def testOps : List Op :=
  [.assign "_6" "copy _1",
   .assign "_7" "bald_elf_common_policy::default_bounds::{closure} {  }",
   .call "_5" "core::option::{core::option::Option<T>}::is_none_or<&'98 bald_script_sections::Sections, bald_elf_common_policy::default_bounds::{closure}<'99, '100, '101, '98>>[bald_elf_common_policy::default_bounds::{impl core::ops::function::FnOnce<(&'_3 bald_script_sections::Sections,), bool> for bald_elf_common_policy::default_bounds::{closure}<'_0, '_1, '_2, '_3>}<'99, '100, '101, '98>, {built_in impl core::marker::Destruct for bald_elf_common_policy::default_bounds::{closure}<'99, '100, '101, '98>}](move _6, move _7)"]

private def branch (e : Exit) (src : String) (v : Bool) : Option Nat := do
  let .switch (.value operand) _ _ := e | none
  guard (operand == src)
  e.edges.lookup (.arm (toString v))

/-- Follow the actual successors. Only the local copies, the zero-capture
closure and the pinned Option adapter are supported before returning Unit.
In particular neither a call on &mut Resolution nor a store through it
can produce a successful trace. -/
def short (p : Program) (args : Args σ) (third : Bool) (r : Resolution (σ := σ)) :
    Nat → Nat → Option (List Nat × Resolution (σ := σ))
  | 0, _ => none
  | n+1, pc => do
    let some b ← p[pc]? | none
    let next ← match b.ops, b.exit with
      | [.assign "_4" "copy _3"], e => branch e "move _4" third
      | [.assign "_5" "copy (*_1).has_common"], e => do
        let .provides := args | none
        branch e "move _5" r.has_common
      | [], .jump dst => some dst
      | [.assign "_0" "()"], .jump dst => do
        let some ⟨[],.ret⟩ ← p[dst]? | none
        some dst
      | os, .jump dst => do
        let .bounds script predicate := args | none
        guard (os == testOps)
        let some ⟨[],e⟩ ← p[dst]? | none
        let .ok v := (core.option.Option.is_none_or predicate script ()).match | none
        branch e "move _5" v
      | _, _ => none
    match b.ops with
    | [.assign "_0" "()"] => return ([pc,next],r)
    | _ =>
      let (rest,out) ← short p args third r n next
      let here := match b.exit with
        | .jump dst => if b.ops == testOps then [pc,dst] else [pc]
        | _ => [pc]
      return (here ++ rest,out)

def bounds (script : Option (Script σ)) (pred : Predicate σ) (relocatable : Bool)
    (r : Resolution (σ := σ)) :=
  short fn_bounds (.bounds script pred) relocatable r 5 0

def provides (lld : Bool) (r : Resolution (σ := σ)) :=
  short fn_provides .provides lld r 3 0

theorem noScript (pred : Predicate σ) (r : Resolution (σ := σ)) :
    bounds none pred false r = some ([0,1,2,3,4,13],r) := by rfl

theorem relocatable (s : Option (Script σ)) (pred : Predicate σ) (r : Resolution (σ := σ)) :
    bounds s pred true r = some ([0,4,13],r) := by rfl

theorem gnu (r : Resolution (σ := σ)) :
    provides false r = if r.has_common then none else some ([0,1,35,36],r) := by
  have onFlag (b : Bool) :
      provides false { r with has_common := b } =
        if b then none else some ([0,1,35,36],{ r with has_common := b }) := by
    cases b <;> rfl
  exact onFlag r.has_common

theorem lld (r : Resolution (σ := σ)) :
    provides true r = some ([0,35,36],r) := by rfl

#print axioms noScript
#print axioms relocatable
#print axioms gnu
#print axioms lld
end bald_undefined_diagnose.DriverBinderQuiet
