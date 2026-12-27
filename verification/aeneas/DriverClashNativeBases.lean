import Control_bald_elf_reserved_symbols

/-! Normal control projection of check_table_bases. Follow the operands of the
two switches on the GNU non-PIC path. Even the machine test is immaterial
here. Only interpret iteration of a slice of statically known length zero.
None is outside this projection, not a Rust error. -/
namespace LinkReference.Equivalence.DriverClashNative
open Aeneas.Control Control_bald_elf_reserved_symbols

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private def block (p : Program) (i : Nat) := p[i]?.join

private def select (p : Program) (i : Nat) (ops : List Op) (t : Test) (value : String) :
    Option Nat := do
  let some ⟨actual,.switch test arms none⟩ := block p i | none
  guard (actual == ops && test == t)
  arms.lookup value

def bases (p : Program) (lld dynamic : Bool) : Option Unit := do
  let some ⟨[.assign "_7" "&(*_2) with_metadata(read _2.metadata)",.call "_6" first],.jump a⟩ :=
    block p 0 | none
  guard (first == "core::slice::{[T]}::first<'251, &'245 bald_input_types::ObjectFile<'246>>(move _7)")
  let some ⟨[.assign "_8" closure,.call "_5" machine],.jump b⟩ := block p a | none
  guard (closure == "bald_elf_reserved_symbols::check_table_bases::{closure} {  }" &&
    machine == "core::option::{core::option::Option<T>}::is_some_and<&'316 &'317 bald_input_types::ObjectFile<'318>, bald_elf_reserved_symbols::check_table_bases::{closure}<'319, '320, '321, '322, '316, '317, '318>>[bald_elf_reserved_symbols::check_table_bases::{impl core::ops::function::FnOnce<(&'_4 &'_5 bald_input_types::ObjectFile<'_6>,), bool> for bald_elf_reserved_symbols::check_table_bases::{closure}<'_0, '_1, '_2, '_3, '_4, '_5, '_6>}<'319, '320, '321, '322, '316, '317, '318>, {built_in impl core::marker::Destruct for bald_elf_reserved_symbols::check_table_bases::{closure}<'319, '320, '321, '322, '316, '317, '318>}](move _6, move _8)")
  let c ← select p b [.assign "_12" "copy _3",.assign "_13" "copy _5",
    .assign "_11" "(move _12, move _13)"] (.value "copy _11.0") (toString lld)
  let d ← select p c [.assign "_14" "&shallow _11.0",.assign "_15" "&shallow _11.1",
    .assign "_20" "copy _4"] (.value "move _20") (toString dynamic)
  let some ⟨[.assign "_84" names,.assign "_22" "&(*_84)",.assign "_21" "&(*_22)",
    .assign "_10" cast],.jump e⟩ := block p d | none
  guard (names == "read bald_elf_reserved_symbols::check_table_bases::{promoted_const#2}<'427, '428, '429, '430>" &&
    cast == "unsize_cast<&'435 [&'436 [u8]], 0usize>(move _21)")
  let some ⟨[.assign "_9" "&(*_10) with_metadata(read _10.metadata)",.assign "_28" "copy _9",
    .call "_27" iter],.jump f⟩ := block p e | none
  guard (iter == "core::slice::iter::{impl core::iter::traits::collect::IntoIterator<&'a T, core::slice::iter::Iter<'a, T>> for &'a [T]}::into_iter<'448, &'449 [u8]>(move _28)")
  let some ⟨[.assign "_29" "move _27"],.jump g⟩ := block p f | none
  let some ⟨[.assign "_32" "&mut _29",.assign "_31" "&two-phase-mut (*_32)",
    .call "_30" step],.jump h⟩ := block p g | none
  guard (step == "core::slice::iter::{impl core::iter::traits::iterator::Iterator<&'a T> for core::slice::iter::Iter<'a, T>}::next<'477, '483, &'478 [u8]>(move _31)")
  let i ← select p h [] (.variant "_30") "core::option::Option::None"
  let some ⟨[.assign "_81" "()",.assign "_0" "core::result::Result::Ok { _0: move _81 }"],
    .jump j⟩ := block p i | none
  let some ⟨[],.ret⟩ := block p j | none
  return ()

theorem staticBases : bases fn_bases false false = some () := by decide +kernel

theorem otherPolicy : bases fn_bases true false = none ∧ bases fn_bases false true = none := by
  decide +kernel

#print axioms staticBases
#print axioms otherPolicy
end LinkReference.Equivalence.DriverClashNative
