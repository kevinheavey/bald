import Control_bald_elf_finish

/-! Typed short-circuit trees from finish_link_expanded. Every call on a
skipped edge can have an arbitrary Boolean result. The separate operation
trace checks that these calls are not even entered. -/
namespace DriverPostEdit
open Aeneas.Control Boolean Data Control_bald_elf_finish
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- In the unchecked extraction a temporary before the first options
binding disappears. The two complete sets of names are checked by the
same proofs. The runner also checks which numbering was selected. -/
def checked : Bool :=
  match data_fn_postEdit.row? 659 with
  | some [⟨"_978", _⟩] => true
  | _ => false

def localName (n : Nat) := "_" ++ toString (if checked then n else n - 1)

def guardTree (entry stop : Nat) (place : String) :=
  project bool_fn_postEdit {
    entry
    stop := fun pc => if pc == stop then some (.place place) else none
    inputs := [("(*(*_153).elf).layout.gc_sections", .input "gc"),
      ("(*(*_153).elf).linking.ld_lld", .input "lld"),
      ("(*(*_153).elf).linking.force_common", .input "force"),
      ("(*(*_153).elf).linking.no_define_common", .input "noDefine"),
      (localName 602 ++ ".has_common", .input "common")]
    external := fun _ w => match w.value with
      | .call "bald_args_elf::{bald_args_elf::OutputKind}::is_relocatable" [_] => some (.input "rel")
      | .call "bald_elf_section_edits::stabs::needed" _ => some (.input "needed")
      | .call "bald_layout_common_storage::requires_all_storage" _ => some (.input "storage")
      | .call "bald_elf_finish_post_resolution::icf_needs_alignment" _ => some (.input "alignment")
      | _ => none }

def stabs := guardTree 520 530 (localName 940)
def storage := guardTree 530 541 (localName 954)
def alignIcf := guardTree 541 547 (localName 968)

/-- Feed precisely the three produced locals into the final disjunction. -/
def rebuild : Option Expr := do
  let edits ← stabs
  let common ← storage
  let align ← alignIcf
  project bool_fn_postEdit {
    entry := 547
    inputs := [((localName 940), edits), ((localName 954), common), ((localName 968), align)]
    stop := fun pc => match pc with
      | 550 => some (.value true)
      | 659 => some (.value false)
      | _ => none }

def guards (input : String → Bool) :=
  [stabs, storage, alignIcf, rebuild].map (Option.map (Expr.eval input))

theorem guards_false (input : String → Bool)
    (gc : input "gc" = false) (gnu : input "lld" = false) (clear : input "common" = false) :
    guards input = [some false, some false, some false, some false] := by
  have a : stabs = some (.branch (.input "gc")
      (.branch (.input "lld") (.const false)
        (.branch (.input "rel") (.const false) (.input "needed"))) (.const false)) := rfl
  let check := Expr.branch (.input "noDefine") (.const false)
    (.branch (.input "common") (.input "storage") (.const false))
  have b : storage = some (.branch (.input "rel")
      (.branch (.input "force") check (.const false)) check) := rfl
  have c : alignIcf = some (.branch (.input "lld") (.input "alignment") (.const false)) := rfl
  have d : rebuild = (do
      let x ← storage
      let y ← stabs
      let z ← alignIcf
      return Expr.branch x (.const true) (.branch y (.const true)
        (.branch z (.const true) (.const false)))) := rfl
  simp [guards, d, a, b, c, Expr.eval, gc, gnu, check, clear]

#print axioms guards_false
end DriverPostEdit
