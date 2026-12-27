import DriverDriveImplicitRows
import Control_bald_input_load
import Control_bald_chroot

/-! Relative operands on the normal path from InputContext::resolve
to Cow::Borrowed. Interpret as_deref as preserving the option tag and
Path::has_root on Unix as a leading slash. No semantics for under. -/
namespace LinkReference.Equivalence.DriverRefusalDisk
open Aeneas.Control Data DriverDriveImplicit
open Control_bald_input_load Control_bald_chroot

def delegate (t : Table) : Bool :=
  walk fn_resolveInput t 0 none [
    ⟨0, .straight, [
      ⟨"_4", .other "&(*_1).chroot"⟩,
      ⟨"_3", .call "core::option::{core::option::Option<T>}::as_deref" [.move "_4" .other]⟩], []⟩,
    ⟨1, .straight, [
      ⟨"_5", .other "&(*_2) with_metadata(read _2.metadata)"⟩,
      ⟨"_0", .call "bald_chroot::resolve" [.move "_3" .other, .move "_5" .other]⟩], []⟩,
    ⟨2, .straight, [], []⟩]

def borrowed (t : Table) (rooted absolute : Bool) : Bool :=
  let test : List Row := if rooted then [
    ⟨1, .straight, [
      ⟨"_5", .other "&(_1 as variant core::option::Option::Some)._0"⟩,
      ⟨"_3", .other "&shallow _1"⟩,
      ⟨"_7", .other "&(*_2) with_metadata(read _2.metadata)"⟩,
      ⟨"_6", .call "std::path::{std::path::Path}::has_root" [.move "_7" .other]⟩], []⟩,
    ⟨2, .flag "move _6" absolute, [], []⟩,
    ⟨6, .straight, [], []⟩] else []
  walk fn_resolvePath t 0 none (⟨0, .tag "_1" (optTag rooted), [], []⟩ :: test ++ [
    ⟨8, .straight, [
      ⟨"_11", .other "&(*_2) with_metadata(read _2.metadata)"⟩,
      ⟨"_0", .construct "alloc::borrow::Cow<'19, std::path::Path, std::path::PathBuf>"
        (some 0) [.move "_11" .other]⟩], []⟩,
    ⟨9, .straight, [], []⟩])

/-- Preserve the caller's resolver on unverified paths. -/
def resolve (root : Option String) (other : String → String) (p : String) : String :=
  if delegate data_fn_resolveInput &&
      borrowed data_fn_resolvePath root.isSome (p.startsWith "/") then p else other p

theorem relative (root : Option String) (other : String → String) {p : String}
    (h : p.startsWith "/" = false) : resolve root other p = p := by
  have code : ∀ b : Bool, (delegate data_fn_resolveInput &&
      borrowed data_fn_resolvePath b false) = true := by decide +kernel
  simp only [resolve,h,code,ite_true]

theorem rejectChanges :
    borrowed data_fn_resolvePath true true = false ∧
    borrowed (data_fn_resolvePath.withRow 8 []) false false = false ∧
    delegate (data_fn_resolveInput.withRow 1 []) = false := by decide +kernel

#print axioms relative
#print axioms rejectChanges
end LinkReference.Equivalence.DriverRefusalDisk
