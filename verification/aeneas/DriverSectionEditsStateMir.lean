import Control_bald_elf_section_edits
import DriverSectionEditsStateFeatures

/-! Normal ULLBC projection. Generate Control_bald_elf_section_edits in each
catalog mode with scripts/aeneas-control.sh's control_environment and frontend
(--ullbc --dest "$PWD" -- --locked --no-default-features --lib -p bald-elf-section-edits).
Use control_program with the following four manifest lines.

    elf-section-edits +common bald_elf_section_edits::discard_common
    elf-section-edits +refs bald_elf_section_edits::check_script_discarded_references
    elf-section-edits +has check_script_discarded_references::{impl * for *::{closure#2}<*>}::call_mut
    elf-section-edits +keep discard_common::{impl * for *::{closure}<*>}::call_once

Only direct local writes and the listed calls are interpreted. Unsupported
operations, aborts, missing blocks and fuel exhaustion cannot return success.
Shared borrows of immutable fields carry their value. Script payloads are
erased, and a call needing one blocks. The slice iterator is used once. -/

open Aeneas Aeneas.Std Result Control_bald_elf_section_edits
open Aeneas.Control Aeneas.Control.Data
namespace bald_elf_section_edits.DriverSectionEditsState
open bald_input_types (ObjectFile)
open bald_resolve_types (Resolution)
open bald_section_class.features

variable {σ : Type} [Foreign σ]

/-- Decode the actual predicate body, including its capture and field read. -/
def testFile (p : Program) (lld : Bool) (file : ObjectFile (σ := σ)) : Result Bool :=
  match p[0]?, p[1]? with
  | some (some (Aeneas.Control.Block.mk [.assign "_3" "noretag move _2.0",
      .assign "_4" "copy (*(*_3)).section_features", .assign "_5" "copy (*(*_1)._0)",
      .call "_0" "bald_section_class::features::{bald_section_class::features::SectionFeatures}::has_excluded(move _4, move _5)"] (.jump 1))),
    some (some (Aeneas.Control.Block.mk [] .ret)) => SectionFeatures.has_excluded file.section_features lld
  | _, _ => fail .undef

def predicate (p : Program) : core.ops.function.FnMut Bool (ObjectFile (σ := σ)) Bool where
  FnOnceInst := ⟨testFile p⟩
  call_mut b file := do
    let hit ← testFile p b file
    ok (hit, b)

def scan (files : Slice (ObjectFile (σ := σ))) (lld : Bool) : Result Bool := do
  let i ← core.slice.Slice.iter files
  let (found, _) ← core.slice.iter.IteratorSliceIter.any (predicate fn_has) i lld
  ok found

theorem scan_gnu (files : Slice (ObjectFile (σ := σ))) :
    scan files false = ok (files.val.any excludedGNU) := by
  have call (x : ObjectFile (σ := σ)) :
      (predicate fn_has).call_mut false x = ok (excludedGNU x, false) := by
    change (do let hit ← SectionFeatures.has_excluded x.section_features false; ok (hit, false)) = _
    simp [gnu_bit, excludedGNU]
  simp [scan, core.slice.Slice.iter,
    core.slice.iter.IteratorSliceIter.any_eq _ _ _ call]

namespace Mir

def value? {α : Type} (r : Result α) : Option α :=
  match r.match with
  | .ok a => some a
  | _ => none

inductive Val (σ : Type) [Foreign σ] where
  | live (r : Resolution (σ := σ))
  | bit (b : Bool)
  | script (s : Option Unit)
  | nested (s : Option (Option Unit))
  | common (has : Bool)
  | checkFile (lld : Bool)
  | inert
  | files (query : Bool → Result Bool)
  | iter (query : Bool → Result Bool)
  | unit
  | success

abbrev Locals (σ : Type) [Foreign σ] := List (String × Val σ)

def read (m : Locals σ) : Arg → Option (Val σ)
  | .copy "(_5 as variant core::option::Option::Some)._0" _ => do
    let .nested (some s) ← m.lookup "_5" | none
    return .script s
  | .copy x _ | .move x _ => m.lookup x
  | _ => none

def keep : core.ops.function.FnOnce Bool Unit Bool :=
  ⟨fun b _ => match fn_keep[0]? with
    | some (some (Aeneas.Control.Block.mk [.assign "_3" "noretag move _2.0", .assign "_0" "copy (*_1._0)"] .ret)) => ok b
    | _ => fail .undef⟩

def eval (m : Locals σ) : Rhs → Option (Val σ)
  | .use arg => read m arg
  | .other "&(*_6).has_common" => do
    let .live r ← m.lookup "_6" | none
    return .bit r.has_common
  | .other "&(*_6) with_metadata(read _6.metadata)" => m.lookup "_6"
  | .other "&two-phase-mut _28" => m.lookup "_28"
  | .other "&_10" => m.lookup "_10"
  | .other "&_11" => m.lookup "_11"
  | .other "&_14" => m.lookup "_14"
  | .other "&_16" => m.lookup "_16"
  | .construct "()" none [] => some .unit
  | .construct "core::result::Result<(), anyhow::Error>" (some 0) [a] => do
    let .unit ← read m a | none
    return .success
  | .construct tyName none args => do
    match String.ofList (tyName.toList.takeWhile (· != '<')), ← args.mapM (read m) with
    | "bald_elf_section_edits::discard_common::{closure}", [.bit b] => return .common b
    | "bald_elf_section_edits::check_script_discarded_references::{closure}", [.script none] =>
      return .inert
    | "bald_elf_section_edits::check_script_discarded_references::{closure#1}", [.bit _, .bit _] =>
      return .inert
    | "bald_elf_section_edits::check_script_discarded_references::{closure#2}", [.bit b] =>
      return .checkFile b
    | _, _ => none
  | .call "core::option::{core::option::Option<T>}::filter" [a, f] => do
    let .script s ← read m a | none
    match ← read m f with
    | .common b => return .script (← value? (core.option.Option.filter keep s b))
    | .inert => return .script (← value? (core.option.Option.filter
        (⟨fun _ _ => fail .undef⟩ : core.ops.function.FnOnce Unit Unit Bool) s ()))
    | _ => none
  | .call "core::option::{core::option::Option<T>}::and_then"
      [a, .constant "const bald_script_claim::{bald_script_claim::Discards<'s>}::new<'0>"] => do
    let .script s ← read m a | none
    return .script (← value? (core.option.Option.and_then
      (⟨fun _ _ => fail .undef⟩ : core.ops.function.FnOnce Unit Unit (Option Unit)) s ()))
  | .call "core::option::{core::option::Option<T>}::is_none" [a] => do
    let .script s ← read m a | none
    return .bit s.isNone
  | .call "core::slice::{[T]}::iter" [a] => do
    let .files q ← read m a | none
    return .iter q
  | .call "core::slice::iter::{impl core::iter::traits::iterator::Iterator<&'a T> for core::slice::iter::Iter<'a, T>}::any"
      [a, f] => do
    let .iter q ← read m a | none
    let .checkFile b ← read m f | none
    return .bit (← value? (q b))
  | _ => none

def write (m : Locals σ) (w : Write) : Option (Locals σ) := do
  guard (w.place.toList.head? == some '_' && w.place.toList.tail.all Char.isDigit)
  return (w.place, ← eval m w.value) :: m

def select (m : Locals σ) : Test → Option String
  | .variant x => do
    let b ← match ← m.lookup x with
      | .nested s => some s.isSome
      | .script s => some s.isSome
      | _ => none
    return if b then "core::option::Option::Some" else "core::option::Option::None"
  | .value x => do
    guard (x.toList.take 5 == "move ".toList)
    let .bit b ← m.lookup (String.ofList (x.toList.drop 5)) | none
    return if b then "true" else "false"

inductive Outcome (σ : Type) [Foreign σ] where
  | returned (r : Resolution (σ := σ))
  | pending (pc : Nat)

def run (p : Program) (data : Table) (live : String) :
    Nat → Nat → Locals σ → Option (Outcome σ)
  | 0, pc, _ => some (.pending pc)
  | n+1, pc, m => do
    let some block ← p[pc]? | none
    guard (block.ops.all fun op => match op with
      | .assign .. | .call .. => true
      | _ => false)
    let row ← data.row? pc
    let next ← row.foldlM write m
    match block.exit with
    | .abort => none
    | .ret =>
      let .success ← next.lookup "_0" | none
      let .live r ← next.lookup live | none
      return .returned r
    | .jump dst => run p data live n dst next
    | .switch t arms fallback =>
      let key ← select next t
      let dst ← arms.lookup key <|> fallback
      run p data live n dst next

end Mir
#print axioms scan_gnu
end bald_elf_section_edits.DriverSectionEditsState
