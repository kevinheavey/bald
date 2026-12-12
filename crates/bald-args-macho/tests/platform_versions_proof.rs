#![cfg(kani)]

use bald_args_macho::MachoArgs;
use std::mem::ManuallyDrop;

type Version = (u32, u32, u32);

#[kani::proof]
#[kani::stub(std::backtrace::Backtrace::capture, std::backtrace::Backtrace::disabled)]
fn explicit_platform_versions_preserve_the_last_request_for_each_allowed_platform() {
    let mut args = ManuallyDrop::new(MachoArgs::default());
    assert!(!args.has_platform_version() && args.platform.variant.is_none());

    // Start at any reachable shape of the explicit-platform history. Deployment
    // and SDK words retain all 32 bits and platform IDs can be any u32.
    let prior: Option<Version> = kani::any();
    let zippered: bool = kani::any();
    let has_sdk_override: bool = kani::any();
    kani::assume(!zippered || prior.is_some_and(|version| version.0 == 1) && !has_sdk_override);
    let catalyst = zippered.then(|| (6, kani::any(), kani::any()));
    if let Some(primary) = prior {
        args.platform.source = bald_args_macho::PlatformSource::Explicit;
        args.platform.version = primary;
    }
    args.platform.variant = catalyst;
    args.platform.sdk_version = has_sdk_override.then(kani::any);
    let next: Version = kani::any();

    // macOS (1) and Mac Catalyst (6) may share an image. Each has its own
    // deployment and SDK tuple. Every other platform must be the sole platform.
    let distinct = prior.is_some_and(|old| old.0 != next.0);
    let compatible_pair = prior.is_some_and(|old| matches!((old.0, next.0), (1, 6) | (6, 1)));
    let wants_pair = zippered || distinct;
    let supported = (!distinct || compatible_pair) && (!wants_pair || !has_sdk_override);

    let result = ManuallyDrop::new(args.set_platform_version(next));
    assert_eq!(result.is_ok(), supported);
    if result.is_ok() {
        assert!(args.platform.source == bald_args_macho::PlatformSource::Explicit);
        if wants_pair {
            let primary = prior.unwrap();
            let mac = if next.0 == 1 { next } else { primary };
            let cat = if next.0 == 6 { next } else { catalyst.unwrap_or(primary) };
            assert_eq!(args.platform.version, mac);
            assert_eq!(args.platform.variant, Some(cat));
        } else {
            assert_eq!(args.platform.version, next);
            assert!(args.platform.variant.is_none());
        }
    }
    kani::cover!(distinct && next.0 == 1 && result.is_ok());
    kani::cover!(zippered && next.0 == 6 && result.is_ok());
    kani::cover!(compatible_pair && has_sdk_override && result.is_err());
}
