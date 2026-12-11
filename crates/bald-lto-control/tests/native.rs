#![cfg(kani)]

use bald_lto_control::native::{needs_module_list, options};

fn check_native_prefix(input: [&str; 3], first: &str, second: &str) {
    let mut words = options(input.into_iter());
    let head = words.next().unwrap();
    assert_eq!(head.name, "thinlto-prefix-replace");
    assert_eq!(head.value, Some(first));
    let next = words.next().unwrap();
    assert_eq!(next.name, "thinlto-prefix-replace");
    assert_eq!(next.value, Some(second));
    assert!(words.next().is_none());
}

#[allow(dead_code, reason = "called by a Kani stub")]
fn unexpected_split<P>(_: &str, _: P) -> Option<(&str, &str)> {
    panic!("a normalized prefix record fell through to generic option parsing");
}

#[kani::proof]
#[kani::stub(str::split_once, unexpected_split)]
#[kani::unwind(30)]
fn native_linker_options_consume_only_the_prefix_companion() {
    let first_has_native: bool = kani::any();
    if first_has_native {
        check_native_prefix(
            ["thinlto-prefix-replace=a;b", "bald-thinlto-native-prefix=a;b;c", "thinlto-prefix-replace=d;e"],
            "a;b;c",
            "d;e",
        );
    } else {
        check_native_prefix(
            ["thinlto-prefix-replace=a;b", "thinlto-prefix-replace=d;e", "bald-thinlto-native-prefix=d;e;f"],
            "a;b",
            "d;e;f",
        );
    }
    kani::cover!(first_has_native, "the next prefix has no native directory");
    kani::cover!(!first_has_native, "the next prefix supplies its own native directory");
}

#[kani::proof]
#[kani::unwind(9)]
fn a_nonempty_third_prefix_field_is_the_condition_for_requiring_a_list() {
    let bytes: [u8; 6] = kani::any();
    let len: usize = kani::any();
    kani::assume(len <= bytes.len());
    let value = &bytes[..len];
    let mut separators = 0;
    let mut native = false;
    for &byte in value {
        if separators == 2 {
            native = true;
        } else if byte == b';' {
            separators += 1;
        }
    }
    assert_eq!(needs_module_list(value), native);
    kani::cover!(separators == 2 && !native, "an explicitly empty native prefix");
    kani::cover!(native, "a nonempty native prefix");
}
