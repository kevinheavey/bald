#![cfg(kani)]

use bald_args_diagnostics::Diagnostics;
use bald_wasm_options::Options;
use bald_wasm_select::select::missing_export;
use bald_wasm_unresolved::{Flag, Requests};
use std::mem::ManuallyDrop;
use std::sync::atomic::{AtomicBool, Ordering};

// This policy never reads the hash tables initialized by Options.
struct FixtureKeys<T>(std::marker::PhantomData<T>);
#[allow(dead_code, reason = "called through Kani stubbing")]
impl<T: 'static> FixtureKeys<T> {
    fn read<F: FnOnce(&T) -> R, R>(_: &'static std::thread::LocalKey<T>, read: F) -> R {
        let seed = std::cell::Cell::new((0u64, 0u64));
        read((&seed as &dyn std::any::Any).downcast_ref::<T>().unwrap())
    }
}

static WARNING: AtomicBool = AtomicBool::new(false);
#[allow(dead_code, reason = "observes the warning sink without terminal I/O")]
fn warning(_: &Diagnostics, _: std::fmt::Arguments<'_>) {
    assert!(!WARNING.swap(true, Ordering::Relaxed));
}

#[allow(dead_code, reason = "diagnostic bytes are checked in the executable survey")]
fn formatted(_: std::fmt::Arguments<'_>) -> String {
    String::new()
}

#[kani::proof]
#[kani::unwind(17)]
#[kani::stub(std::thread::LocalKey::<std::cell::Cell<(u64, u64)>>::with, FixtureKeys::<std::cell::Cell<(u64, u64)>>::read)]
#[kani::stub(bald_args_diagnostics::Diagnostics::warn, warning)]
#[kani::stub(std::fmt::format, formatted)]
fn unresolved_requests_route_a_missing_export_to_the_right_budget() {
    let (warn, allow, import, fatal, quiet): (bool, bool, bool, bool, bool) = kani::any();
    let mode = kani::any::<u8>();
    let mut requests = Requests::default();
    if warn {
        requests.apply(Flag::Warn);
    }
    if allow {
        requests.apply(Flag::AllowUndefined);
    }
    if import {
        requests.apply(Flag::ImportUndefined);
    }
    match mode {
        0 => requests.apply(Flag::Symbols("ignore-all")),
        1 => requests.apply(Flag::Symbols("import-dynamic")),
        2 => requests.apply(Flag::Symbols("report-all")),
        _ => (),
    }
    let mut opts = ManuallyDrop::new(Options::default());
    opts.unresolved = requests.resolve().unwrap();
    opts.diagnostics.error_limit = kani::any();
    let diagnostics = ManuallyDrop::new(Diagnostics::default());
    if fatal {
        diagnostics.report_warnings_as_errors();
    }
    if quiet {
        diagnostics.silence();
    }
    // Keep allocation and capacity fixed while exercising both budget boundaries.
    const BEFORE: usize = 2;
    let mut errors = ManuallyDrop::new(Vec::with_capacity(BEFORE + 1));
    errors.push(String::new());
    errors.push(String::new());
    missing_export(&opts, &diagnostics, "symbol", &mut errors);
    let reports = !allow && mode >= 2;
    let hard = reports && (!warn || (fatal && !quiet));
    let append = hard && (opts.diagnostics.error_limit == 0 || BEFORE <= opts.diagnostics.error_limit);
    assert_eq!(errors.len(), BEFORE + usize::from(append));
    assert_eq!(WARNING.load(Ordering::Relaxed), reports && warn && !(fatal && !quiet));
    kani::cover!(warn && fatal && !quiet && append && BEFORE == opts.diagnostics.error_limit);
    kani::cover!(hard && !append);
    kani::cover!(allow && warn && fatal && !append);
    kani::cover!(quiet && !warn && append);
}
