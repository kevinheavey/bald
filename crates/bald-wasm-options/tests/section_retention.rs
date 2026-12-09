#![cfg(kani)]

use bald_wasm_options::Options;
use bald_wasm_output_kind::{
    Flag, Requests,
    link::{LinkOptions, Strip},
    table,
};
use std::mem::ManuallyDrop;
mod support;

#[kani::proof]
#[kani::unwind(5)]
#[kani::stub(std::thread::LocalKey::<std::cell::Cell<(u64, u64)>>::with, support::FixtureKeys::<std::cell::Cell<(u64, u64)>>::read)]
fn strip_and_named_exceptions_reach_the_section_writers() {
    let keep_sections = std::collections::HashSet::from(["name".to_owned()]);
    let mut opts = ManuallyDrop::new(Options { keep_sections, ..Default::default() });
    let partial = kani::any();
    let all = kani::any();
    let debug = kani::any();
    let compress = kani::any();
    let mut output = Requests::default();
    if partial {
        output.apply(Flag::Relocatable);
    }
    let mut strip = if all { Strip::All } else { Strip::None };
    if debug {
        strip.strip_debug();
    }
    let validated = LinkOptions { strip, compress, ..Default::default() }
        .validate(output, table::Configured::Ready(table::Policy::default()));
    assert_eq!(validated.is_err(), compress && (partial || !(all || debug)));
    let Ok(validated) = validated else { return };
    opts.sections = validated.sections;
    let named: bool = kani::any();
    let queried = if named { "name" } else { "producers" };
    assert_eq!(opts.keep_metadata(queried), !all || named);
    kani::cover!(all && partial && named);
    kani::cover!(all && compress && !named);
}

#[kani::proof]
#[kani::unwind(16)]
#[kani::stub(std::thread::LocalKey::<std::cell::Cell<(u64, u64)>>::with, support::FixtureKeys::<std::cell::Cell<(u64, u64)>>::read)]
fn custom_section_filter_preserves_every_other_bounded_name() {
    use bald_wasm_output_kind::link::Sections;
    let bytes: [u8; 13] = kani::any();
    // Every shorter valid name is reachable by following it with 0xff.
    let name = bytes.utf8_chunks().next().unwrap().valid();
    let mut opts = ManuallyDrop::new(Options::default());
    let (debug, all, compress) = kani::any();
    opts.sections = match (all, debug) {
        (true, _) => Sections::StripAll { compress },
        (false, true) => Sections::StripDebug { compress },
        (false, false) => Sections::Keep,
    };
    let should_keep = match name.as_bytes() {
        b".llvmbc" | b".llvmcmd" => false,
        [b'.', b'd', b'e', b'b', b'u', b'g', b'_', ..] => !(debug || all),
        _ => true,
    };
    assert_eq!(opts.keep_custom(name), should_keep);
    kani::cover!(all && name == ".llvmbc.extra");
    kani::cover!(debug && name == ".debug_");
}
