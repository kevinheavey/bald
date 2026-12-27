import DriverPostEditGuards

/-! Complete operations, including conditional drops (which do not occur
in the data rows). The observation ends at the jump to the storage query. -/
namespace DriverPostEdit
open Aeneas.Control Data Control_bald_elf_finish
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

def block (pc : Nat) := fn_postEdit[pc]?.join

private def readTest (dst : Nat) (src : String) (yes no : Nat) : Option Block :=
  some ⟨[.assign (localName dst) ("copy " ++ src)],
    .switch (.value ("move " ++ localName dst)) [("true",yes),("false",no)] none⟩

private def setFalse (dst pc : Nat) : Option Block :=
  some ⟨[.assign (localName dst) "const false"], .jump pc⟩

def elf := "(*(*_153).elf)."
def kindTest := "bald_args_elf::{bald_args_elf::OutputKind}::is_relocatable"

/-- Includes both possible force and no-define shortcuts. No omitted
operations in these blocks, in particular no mutable borrow, drop, file
push, table update, materialization, or fallible rebuild. -/
theorem effects :
    [520,529,530,531,532,533,534,535,540,541,546,547,548,549,659].map block = [
      readTest 941 (elf ++ "layout.gc_sections") 521 529,
      setFalse 940 530,
      some ⟨[.assign (localName 956) ("copy " ++ elf ++ "output_kind"),
        .call (localName 955) (kindTest ++ "(move " ++ localName 956 ++ ")")], .jump 531⟩,
      some ⟨[], .switch (.value ("move " ++ localName 955)) [("true",532),("false",533)] none⟩,
      readTest 957 (elf ++ "linking.force_common") 534 540,
      some ⟨[], .jump 534⟩,
      readTest 958 (elf ++ "linking.no_define_common") 540 535,
      readTest 959 (localName 602 ++ ".has_common") 536 540,
      setFalse 954 541,
      readTest 969 (elf ++ "linking.ld_lld") 542 546,
      setFalse 968 547,
      readTest 979 (localName 954) 550 548,
      readTest 980 (localName 940) 550 549,
      readTest 981 (localName 968) 550 659,
      some ⟨[.assign (localName 978) ("move " ++ localName 503)], .jump 660⟩] := by
  unfold block
  rw [← Array.toArray_toList (xs := fn_postEdit)]
  simp only [fn_postEdit, Array.toList_append, List.append_assoc]
  rfl

/-- The Rust ? branches on the returned fold result. A Break transports
the actual residual, never producing the folds binding. -/
theorem fallible :
    [497,503,504,505,506,507,508,1801].map block = [
      some ⟨[], .jump 504⟩, some ⟨[], .jump 504⟩,
      some ⟨[.call (localName 916)
        ("core::result::{impl core::ops::try_trait::Try for core::result::Result<T, E>}::branch<alloc::vec::Vec<bald_input_types::SectionFold>, anyhow::Error>(move " ++ localName 917 ++ ")")], .jump 505⟩,
      some ⟨[], .switch (.variant (localName 916))
        [("core::ops::control_flow::ControlFlow::Continue",506),
         ("core::ops::control_flow::ControlFlow::Break",1801)] none⟩,
      some ⟨[.assign (localName 933)
          ("move (" ++ localName 916 ++ " as variant core::ops::control_flow::ControlFlow::Continue)._0"),
        .assign (localName 915) ("move " ++ localName 933),
        .drop ("conditional_drop[alloc::vec::Vec::{impl core::marker::Destruct for alloc::vec::Vec<T>}::drop_glue<'13127, bald_input_types::SectionFold, alloc::alloc::Global>] " ++ localName 933 ++ " -> bb507 (unwind: bb1811)")], .jump 507⟩,
      some ⟨[.drop ("conditional_drop[core::ops::control_flow::ControlFlow::{impl core::marker::Destruct for core::ops::control_flow::ControlFlow<B, C>}::drop_glue<'13128, core::result::Result<!, anyhow::Error>, alloc::vec::Vec<bald_input_types::SectionFold>>] " ++ localName 916 ++ " -> bb508 (unwind: bb1799)")], .jump 508⟩,
      some ⟨[], .switch (.variant (localName 873)) [("core::option::Option::Some",509)] (some 520)⟩,
      some ⟨[.assign (localName 931)
          ("move (" ++ localName 916 ++ " as variant core::ops::control_flow::ControlFlow::Break)._0"),
        .assign (localName 932) ("move " ++ localName 931),
        .call "_0" ("core::result::{impl core::ops::try_trait::FromResidual<core::result::Result<!, E>> for core::result::Result<T, F>}::from_residual<(), anyhow::Error, anyhow::Error>[core::convert::{impl core::convert::From<T> for T}<anyhow::Error>](move " ++ localName 932 ++ ")")], .jump 1802⟩] := by
  unfold block
  rw [← Array.toArray_toList (xs := fn_postEdit)]
  simp only [fn_postEdit, Array.toList_append, List.append_assoc]
  rfl

#print axioms effects
#print axioms fallible
end DriverPostEdit
