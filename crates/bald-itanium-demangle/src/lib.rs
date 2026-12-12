//! Demangle Itanium C++ names exactly as GNU libiberty does for GNU ld.
//!
//! GNU ld matches `extern "C++"` version-script patterns against
//! `cplus_demangle (name, DMGL_PARAMS | DMGL_ANSI)`, so a pattern such as
//! `vtable for ns::A` or `std::string::size() const` only matches if bald
//! spells the name the same way. `bald-itanium-demangle-expr` parses the
//! name, `bald-itanium-demangle-print` prints it, and this crate prints its
//! expressions.

mod expr;
mod float;
mod llvm_expr;

use bald_itanium_demangle_print::Printer;

/// The demangled spelling of `name`, or `None` when it is not a mangled
/// name libiberty would demangle.
pub fn demangle(name: &[u8]) -> Option<String> {
    let (mut tree, root) = bald_itanium_demangle_expr::parse(name)?;
    let mut printer = Printer::new(&mut tree, expr::expression);
    printer.comp(Some(root));
    printer.finish()
}

/// The LLVM spelling used by wasm-ld, preserving the GNU entry point above.
pub fn demangle_llvm(name: &[u8]) -> Option<String> {
    let (mut tree, root) = bald_itanium_demangle_expr::parse_llvm(name)?;
    let mut printer = Printer::new(&mut tree, expr::expression).llvm();
    printer.comp(Some(root));
    printer.finish()
}

/// A whole-pack selection lasts only for this expression, even when a
/// nested printer returns early. Iterating a pack keeps its own cursor.
#[inline]
fn whole_pack<'t, 'a, T>(printer: &mut Printer<'t, 'a>, print: impl FnOnce(&mut Printer<'t, 'a>) -> T) -> T {
    let previous = printer.with_pack_index(-1);
    let value = print(printer);
    printer.with_pack_index(previous);
    value
}

#[test]
fn nested_pack_selection_restores_the_outer_cursor_on_failure() {
    let (mut tree, _) = bald_itanium_demangle_expr::parse(b"_Z1fv").unwrap();
    let mut printer = Printer::new(&mut tree, expr::expression);
    printer.with_pack_index(5);
    let result = whole_pack(&mut printer, |printer| {
        assert_eq!(printer.with_pack_index(2), -1);
        whole_pack(printer, |inner| {
            assert_eq!(inner.with_pack_index(3), -1);
            None::<()>
        })?;
        Some(())
    });
    assert_eq!(result, None);
    assert_eq!(printer.with_pack_index(0), 5);
}
