#![cfg(kani)]

use bald_args_macho::{MachoArgs, UndefinedTreatment};
use bald_macho_driver_ld64::validate_namespace;
use bald_symbol_pattern::bytes::BytePattern;
use std::mem::ManuallyDrop;

// These diagnostics display one treatment name and use no debug formatting.
#[allow(dead_code, reason = "called through Kani stubbing")]
fn unexpected_debug(_: &str, _: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    panic!("unexpected debug formatting in a namespace diagnostic")
}

// Observe the real formatter at one arbitrary byte without growing a heap
// buffer through each intermediate chunk. These two literals differ in length.
const SUPPRESS: &str = "'-undefined suppress' only valid with '-flat_namespace'";
const WARNING: &str = "'-undefined warning' only valid with '-flat_namespace'";

struct RenderedByte {
    at: usize,
    len: usize,
    byte: Option<u8>,
}

impl std::fmt::Write for RenderedByte {
    fn write_str(&mut self, text: &str) -> std::fmt::Result {
        if let Some(offset) = self.at.checked_sub(self.len)
            && let Some(&byte) = text.as_bytes().get(offset)
        {
            self.byte = Some(byte);
        }
        self.len += text.len();
        Ok(())
    }
}

#[allow(dead_code, reason = "called through Kani stubbing")]
fn render_namespace(arguments: std::fmt::Arguments<'_>) -> String {
    let mut rendered = RenderedByte { at: kani::any(), len: 0, byte: None };
    std::fmt::write(&mut rendered, arguments).unwrap();
    let message = if rendered.len == SUPPRESS.len() { SUPPRESS } else { WARNING };
    assert_eq!(rendered.len, message.len());
    assert_eq!(rendered.byte, message.as_bytes().get(rendered.at).copied());
    message.into()
}

#[kani::proof]
#[kani::stub(std::fmt::format, render_namespace)]
#[kani::stub(<str as std::fmt::Debug>::fmt, unexpected_debug)]
#[kani::stub(std::backtrace::Backtrace::capture, std::backtrace::Backtrace::disabled)]
#[kani::unwind(5)]
fn namespace_validation_prioritizes_undefined_treatment_then_versions_then_exports() {
    let mut args = ManuallyDrop::new(MachoArgs::default());
    let (export, hide, current, compat, shared, bundle, flat): (bool, bool, bool, bool, bool, bool, bool) = kani::any();
    // An unexported list that names nothing (empty, or comments only) does
    // not conflict with exports, as in ld64.lld.
    let named: bool = kani::any();
    let policy = kani::any::<u8>() & 3;
    args.exported_symbols = export.then(Vec::new);
    args.unexported_symbols = hide.then(|| if named { vec![BytePattern::from("_h")] } else { Vec::new() });
    args.current_version = current.then_some(kani::any());
    args.compatibility_version = compat.then_some(kani::any());
    args.bundle = bundle;
    args.flat_namespace = flat;
    args.undefined = match policy {
        0 => UndefinedTreatment::Error,
        1 => UndefinedTreatment::DynamicLookup,
        2 => UndefinedTreatment::Suppress,
        _ => UndefinedTreatment::Warning,
    };
    let lists = export && hide && named;
    let versions = (current || compat) && (!shared || bundle);
    let namespace = !flat && policy >= 2;
    let result = ManuallyDrop::new(validate_namespace(&args, shared));
    assert_eq!(result.is_err(), lists || versions || namespace);
    if let Err(err) = result.as_ref() {
        let expected = if namespace {
            if policy == 2 { SUPPRESS } else { WARNING }
        } else if versions {
            "-current_version and -compatibility_version require -dylib"
        } else {
            "cannot use both exported and unexported symbol lists"
        };
        let actual = err
            .downcast_ref::<&'static str>()
            .copied()
            .or_else(|| err.downcast_ref::<String>().map(String::as_str))
            .expect("expected a text diagnostic");
        let at: usize = kani::any();
        assert_eq!(actual.len(), expected.len());
        assert_eq!(actual.as_bytes().get(at), expected.as_bytes().get(at));
    }
    kani::cover!(lists && versions && namespace);
    kani::cover!(!lists && versions && namespace);
    kani::cover!(!lists && !versions && namespace);
    kani::cover!(flat && policy == 3 && result.is_ok());
    kani::cover!(export && hide && !named && result.is_ok());
}
