#![cfg(kani)]

use bald_args_macho::{MachoArgs, UndefinedTreatment};
use bald_macho_driver_ld64::validate_namespace;
use std::mem::ManuallyDrop;

// The only formatted error at this boundary names the rejected treatment.
// The image survey checks that text for both warning and suppress.
fn formatted_error(_: std::fmt::Arguments<'_>) -> String {
    "formatted".into()
}

#[kani::proof]
#[kani::stub(std::fmt::format, formatted_error)]
#[kani::stub(std::backtrace::Backtrace::capture, std::backtrace::Backtrace::disabled)]
#[kani::unwind(5)]
fn namespace_validation_prioritizes_undefined_treatment_then_versions_then_exports() {
    let mut args = ManuallyDrop::new(MachoArgs::default());
    let (export, hide, current, compat, shared, bundle, flat): (bool, bool, bool, bool, bool, bool, bool) = kani::any();
    let policy = kani::any::<u8>() & 3;
    args.exported_symbols = export.then(Vec::new);
    args.unexported_symbols = hide.then(Vec::new);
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
    let lists = export && hide;
    let versions = (current || compat) && (!shared || bundle);
    let namespace = !flat && policy >= 2;
    let result = ManuallyDrop::new(validate_namespace(&args, shared));
    assert_eq!(result.is_err(), lists || versions || namespace);
    if let Err(err) = result.as_ref() {
        let literal = err.downcast_ref::<&'static str>();
        if !namespace {
            let expected = if versions {
                "-current_version and -compatibility_version require -dylib"
            } else {
                "cannot use both exported and unexported symbol lists"
            };
            let actual = literal.expect("expected a literal diagnostic");
            let at: usize = kani::any();
            assert_eq!(actual.len(), expected.len());
            assert_eq!(actual.as_bytes().get(at), expected.as_bytes().get(at));
        } else {
            assert!(err.downcast_ref::<String>().is_some());
        }
    }
    kani::cover!(lists && versions && namespace);
    kani::cover!(!lists && versions && namespace);
    kani::cover!(!lists && !versions && namespace);
    kani::cover!(flat && policy == 3 && result.is_ok());
}
